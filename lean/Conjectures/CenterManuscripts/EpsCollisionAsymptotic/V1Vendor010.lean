import Mathlib.Algebra.Field.ZMod
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor009
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor001

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.SmoothPairSieveModel =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/SmoothPairSieveModel.lean to the community modules.


namespace AllScalesEPSElliott

open Finset MeasureTheory

noncomputable section

/-- The signed geometric valuation at one prime uniquely determines the two exponents
of a coprime pair. -/
def pairValuation (d e p : ℕ) : ℤ := (e.factorization p : ℤ) - d.factorization p

private theorem pairValuation_info {d e p : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e)
    (hp : p.Prime) :
    (pairValuation d e p = 0 ↔ ¬p ∣ d*e) ∧
      (pairValuation d e p).natAbs = (d*e).factorization p := by
  simp only [pairValuation, Nat.factorization_mul hd he, Finsupp.add_apply, hp.dvd_mul]
  by_cases hpd : p ∣ d
  · have hn : ¬p ∣ e := fun hpe => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpe hde
    have hpos := hp.factorization_pos_of_dvd hd hpd
    simp [Nat.factorization_eq_zero_of_not_dvd hn, hpd, Nat.ne_of_gt hpos]
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero, Int.natAbs_natCast,
      zero_add, Nat.cast_eq_zero, hpd, false_or, and_true]
    exact (Nat.factorization_eq_zero_iff _ _).trans (by simp [hp,he])

private theorem one_factor {d e p : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e)
    (hp : p.Prime) :
    (jumpLaw .total (p:ℝ)⁻¹).real {pairValuation d e p} =
      (if p ∣ d*e then 1-1/(p:ℝ) else 1-2/(p:ℝ)) / (p:ℝ)^((d*e).factorization p) := by
  have h := pairValuation_info hd he hde hp
  rw [prime_jump_cardinality_law .total p hp]
  by_cases hpd : p ∣ d*e
  · have hm : pairValuation d e p ≠ 0 := fun hh => h.1.mp hh hpd
    simp [hpd, hm, h.2, div_eq_mul_inv]
  · simp [hpd,h.1.mpr hpd,Nat.factorization_eq_zero_of_not_dvd hpd]

/-- The sieve main term divided by interval length is the exact mass of a singleton
in the existing independent geometric jump law. -/
theorem smoothPair_sieve_density_eq_model {d e z : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d.Coprime e) (hsd : ∀ p ∈ d.primeFactors, p ≤ z)
    (hse : ∀ p ∈ e.primeFactors, p ≤ z) :
    (independentJumpLaw .total (fun p : Nat.primesLE z => (p:ℕ))).real
        {fun p : Nat.primesLE z => pairValuation d e p} =
      smoothPairProduct z d e / ((d:ℝ)*e) := by
  let probs (p : Nat.primesLE z) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have hp : (d*e).primeFactors ⊆ Nat.primesLE z := by
    intro p h
    have hpr := Nat.prime_of_mem_primeFactors h
    rw [Nat.primeFactors_mul hd he,Finset.mem_union] at h
    exact Nat.mem_primesLE.mpr ⟨h.elim (hsd p) (hse p),hpr⟩
  have hprod : (∏ p ∈ Nat.primesLE z, (p:ℝ)^((d*e).factorization p)) = (d:ℝ)*e := by
    rw [← Finset.prod_subset hp (fun p _ hp' => by
      have hz : (d*e).factorization p = 0 := Finsupp.notMem_support_iff.mp hp'
      simp [hz])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (mul_ne_zero hd he)).symm
  rw [independentJumpLaw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ p : Nat.primesLE z, (jumpLaw .total ((p:ℕ):ℝ)⁻¹).real {pairValuation d e p}) = _
  rw [Finset.prod_coe_sort (Nat.primesLE z) (fun p => (jumpLaw .total (p:ℝ)⁻¹).real {pairValuation d e p})]
  calc
    _ = ∏ p ∈ Nat.primesLE z, (if p ∣ d*e then 1-1/(p:ℝ) else 1-2/(p:ℝ)) /
        (p:ℝ)^((d*e).factorization p) :=
      Finset.prod_congr rfl (fun p hp => one_factor hd he hde (Nat.prime_of_mem_primesLE hp))
    _ = _ := by rw [Finset.prod_div_distrib,hprod]; rfl

def smoothPairDyadicCount (N z : ℕ) (j : ℕ × ℕ) : ℕ :=
  ((Ico N (2*N)).filter (fun n => smoothPart z n = j.1 ∧ smoothPart z (n+1) = j.2)).card

def smoothPairModelMass (z : ℕ) (j : ℕ × ℕ) : ℝ :=
  (independentJumpLaw .total (fun p : Nat.primesLE z => (p:ℕ))).real
    {fun p : Nat.primesLE z => pairValuation j.1 j.2 p}

/-- Direct model comparison on the original half-open dyadic interval, with its full
unabsorbed sieve error. -/
theorem smoothPairSieve_dyadic (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ {d e z N : ℕ}, d ≠ 0 → e ≠ 0 → d.Coprime e →
      (∀ p ∈ d.primeFactors, p ≤ z) → (∀ p ∈ e.primeFactors, p ≤ z) → 2 ≤ z →
      d*e < N → ∀ {D : ℝ}, (z:ℝ) < D →
      let P := smoothPairModelMass z (d,e)
      let V := smoothPairProduct z d e
      |(smoothPairDyadicCount N z (d,e):ℝ)-N*P| ≤
        c*((N*P+V)*Real.exp (-(Real.log D/Real.log z))+D*Real.log D)+1 := by
  obtain ⟨c,hc,hs⟩ := smoothPairSieve_count input
  refine ⟨c,hc,?_⟩
  intro d e z N hd he hde hsd hse hz hN D hD
  have hN0 : 0 < N := (Nat.zero_le (d*e)).trans_lt hN
  have h2N : 1 ≤ 2*N := by omega
  have hi : Ico N (2*N) = Ioc (N-1) (2*N-1) := by
    ext n; simp only [Finset.mem_Ico,Finset.mem_Ioc]; omega
  have h := hs hd he hde hsd hse hz hD (A:=N-1) (B:=2*N-1) (by omega) (by omega)
  dsimp only at h ⊢
  rw [smoothPairDyadicCount,hi,smoothPairModelMass,smoothPair_sieve_density_eq_model hd he hde hsd hse]
  change |((smoothPairStarts (N-1) (2*N-1) z d e).card:ℝ)-_| ≤ _
  rw [Nat.cast_sub hN0,Nat.cast_sub h2N,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  convert h using 1 <;> congr 1 <;> ring

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.ShiftedSmoothPairCRT =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/Applications/ShiftedSmoothPairCRT.lean to the community modules.


/-!
Generalized shifted & arithmetic-progression two-point smooth-part sieve.
For any shift `h ≥ 1`, modulus `M ≥ 1`, residue `b : ℤ`, and cutoff `z ≥ 2`,
let `P := shiftedPrimes z M h = {p ≤ z prime : p ∤ M * h}`. On `P`, the two linear
forms `n` and `n + h` are automatically coprime and independent of the congruence
`n ≡ b [ZMOD M]`, so the dimension-two fundamental sieve lemma reproduces the exact
independent geometric jump law on `P` scaled by `1 / M`.
-/

namespace AllScalesEPSElliott

open Finset MeasureTheory Real
open scoped Classical

noncomputable section

/-- Primes up to `z` coprime to both the progression modulus `M` and the shift `h`. -/
def shiftedPrimes (z M h : ℕ) : Finset ℕ :=
  (Nat.primesLE z).filter (fun p => ¬ p ∣ M * h)

/-- The `P`-smooth part of a natural number `n`. -/
def smoothPartOn (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors ∩ P, p ^ n.factorization p

theorem smoothPartOn_dvd (P : Finset ℕ) (n : ℕ) : smoothPartOn P n ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  · calc smoothPartOn P n = ∏ p ∈ n.primeFactors ∩ P, p ^ n.factorization p := rfl
      _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem smoothPartOn_dvd_smoothPart {P : Finset ℕ} {z : ℕ}
    (hP : P ⊆ Nat.primesLE z) (n : ℕ) : smoothPartOn P n ∣ smoothPart z n := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h1, h2⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨h1, (Nat.mem_primesLE.mp (hP h2)).1⟩

theorem smoothPartOn_le_smoothPart {P : Finset ℕ} {z n : ℕ}
    (hP : P ⊆ Nat.primesLE z) (hn : 0 < n) : smoothPartOn P n ≤ smoothPart z n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' (smoothPart_dvd z n)))
    (smoothPartOn_dvd_smoothPart hP n)

theorem smoothPartOn_primeFactors_subset (P : Finset ℕ) (n : ℕ) :
    (smoothPartOn P n).primeFactors ⊆ P := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q, hq, hdiv⟩ := (hpr.prime.dvd_finsetProd_iff
    (S := n.primeFactors ∩ P) (fun q => q ^ n.factorization q)).mp (Nat.dvd_of_mem_primeFactors hp)
  have hqp := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
  have heq := ((Nat.dvd_prime hqp).mp (hpr.dvd_of_dvd_pow hdiv)).resolve_left hpr.ne_one
  exact heq ▸ (mem_inter.mp hq).2

theorem smoothPartOn_factorization {P : Finset ℕ} {n : ℕ} (_hn : n ≠ 0) (p : ℕ) :
    (smoothPartOn P n).factorization p = if p ∈ P then n.factorization p else 0 := by
  have hne : ∀ q ∈ n.primeFactors ∩ P, q ^ n.factorization q ≠ 0 := fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1).ne_zero
  rw [smoothPartOn, Nat.factorization_prod hne, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hterm (q : ℕ) (hq : q ∈ n.primeFactors ∩ P) :
      n.factorization q * q.factorization p = if q = p then n.factorization p else 0 := by
    have hqp := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
    rw [hqp.factorization, Finsupp.single_apply]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hp : p ∈ P
  · rw [ite_eq_left hp]
    by_cases hpf : p ∈ n.primeFactors
    · simp [mem_inter.mpr ⟨hpf, hp⟩]
    · simp only [mem_inter, hpf, false_and, ↓reduceIte]
      exact (Finsupp.notMem_support_iff.mp hpf).symm
  · simp [hp]

theorem smoothPartOn_mul_eq_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d u : ℕ}
    (hd : d ≠ 0) (hu : u ≠ 0) (hsd : d.primeFactors ⊆ P) :
    smoothPartOn P (d * u) = d ↔ ∀ p ∈ P, ¬ p ∣ u := by
  have hdu : d * u ≠ 0 := mul_ne_zero hd hu
  have hne : smoothPartOn P (d * u) ≠ 0 := ne_zero_of_dvd_ne_zero hdu (smoothPartOn_dvd P (d * u))
  constructor
  · intro heq p hp hdvd
    have hfac := congrArg (fun x => x.factorization p) heq
    rw [smoothPartOn_factorization hdu, ite_eq_left hp, Nat.factorization_mul hd hu,
      Finsupp.add_apply] at hfac
    have hpos := (hP p hp).factorization_pos_of_dvd hu hdvd
    omega
  · intro hndvd
    apply Nat.eq_of_factorization_eq hne hd
    intro p
    rw [smoothPartOn_factorization hdu]
    by_cases hp : p ∈ P
    · rw [ite_eq_left hp, Nat.factorization_mul hd hu, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hndvd p hp), add_zero]
    · rw [ite_eq_right hp]
      symm
      exact Finsupp.notMem_support_iff.mp (fun hmem => hp (hsd hmem))

/-- Admissible smooth pair supported on `shiftedPrimes z M h`. -/
def admissibleShiftedPair (z M h : ℕ) (j : ℕ × ℕ) : Prop :=
  j.1 ≠ 0 ∧ j.2 ≠ 0 ∧ j.1.Coprime j.2 ∧
    j.1.primeFactors ⊆ shiftedPrimes z M h ∧ j.2.primeFactors ⊆ shiftedPrimes z M h

theorem shiftedSmoothPair_admissible {z M h n : ℕ} (hn : 0 < n) :
    admissibleShiftedPair z M h
      (smoothPartOn (shiftedPrimes z M h) n, smoothPartOn (shiftedPrimes z M h) (n + h)) := by
  let P := shiftedPrimes z M h
  have hd : smoothPartOn P n ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' (smoothPartOn_dvd P n)
  have he : smoothPartOn P (n + h) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) (smoothPartOn_dvd P (n + h))
  refine ⟨hd, he, ?_, smoothPartOn_primeFactors_subset P n, smoothPartOn_primeFactors_subset P (n + h)⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hd1 : p ∣ smoothPartOn P n := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ smoothPartOn P (n + h) := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpP : p ∈ P := smoothPartOn_primeFactors_subset P n (Nat.mem_primeFactors.mpr ⟨hp, hd1, hd⟩)
  have hpn : p ∣ n := hd1.trans (smoothPartOn_dvd P n)
  have hpnh : p ∣ n + h := hd2.trans (smoothPartOn_dvd P (n + h))
  have hph : p ∣ h := (Nat.dvd_add_right hpn).mp hpnh
  exact (mem_filter.mp hpP).2 (dvd_mul_of_dvd_right hph M)

theorem admissibleShiftedPair_coprime_mod {z M h : ℕ} {d e : ℕ}
    (had : admissibleShiftedPair z M h (d, e)) : d.Coprime M ∧ e.Coprime M := by
  have hco (a : ℕ) (ha : a ≠ 0) (hsub : a.primeFactors ⊆ shiftedPrimes z M h) : a.Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpM : p ∣ M := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpP : p ∈ shiftedPrimes z M h := hsub (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    exact (mem_filter.mp hpP).2 (dvd_mul_of_dvd_left hpM h)
  exact ⟨hco d had.1 had.2.2.2.1, hco e had.2.1 had.2.2.2.2⟩

/-- CRT residue for the simultaneous system `n ≡ b [ZMOD M]`, `d ∣ n`, `e ∣ n + h`. -/
theorem shifted_crt_residue {M h d e : ℕ} {b : ℤ} (hM : 1 ≤ M)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e) (hdM : d.Coprime M) (heM : e.Coprime M) :
    ∃ r < M * (d * e), ∀ n : ℕ,
      ((n : ℤ) ≡ b [ZMOD (M : ℤ)] ∧ d ∣ n ∧ e ∣ n + h) ↔ n ≡ r [MOD M * (d * e)] := by
  have hepos : 0 < e := Nat.pos_of_ne_zero he
  let c : ℕ := (e - h % e) % e
  have hc_add : (c + h) % e = 0 := by
    dsimp [c]; rw [Nat.add_mod, Nat.mod_mod]
    by_cases h0 : h % e = 0
    · simp [h0]
    · have hlt : h % e < e := Nat.mod_lt h hepos
      have hsub : (e - h % e) % e = e - h % e := Nat.mod_eq_of_lt (by omega)
      rw [hsub, show e - h % e + h % e = e by omega, Nat.mod_self]
  let r1 := (Nat.chineseRemainder hde 0 c).val
  have hr1_d : r1 ≡ 0 [MOD d] := (Nat.chineseRemainder hde 0 c).2.1
  have hr1_e : r1 ≡ c [MOD e] := (Nat.chineseRemainder hde 0 c).2.2
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  let rb : ℕ := (b % (M : ℤ)).toNat
  have hrb_eq : (rb : ℤ) ≡ b [ZMOD (M : ℤ)] := by
    dsimp [rb]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg b hMpos.ne')]
    exact Int.mod_modEq b (M : ℤ)
  have hMde : M.Coprime (d * e) := hdM.symm.mul_right heM.symm
  let r := (Nat.chineseRemainder hMde rb r1).val % (M * (d * e))
  have hrM : r ≡ rb [MOD M] :=
    ((Nat.mod_modEq _ _).of_dvd (Nat.dvd_mul_right M (d * e))).trans (Nat.chineseRemainder hMde rb r1).2.1
  have hrde : r ≡ r1 [MOD d * e] :=
    ((Nat.mod_modEq _ _).of_dvd (Nat.dvd_mul_left (d * e) M)).trans (Nat.chineseRemainder hMde rb r1).2.2
  refine ⟨r, Nat.mod_lt _ (mul_pos hM (mul_pos (Nat.pos_of_ne_zero hd) hepos)), fun n => ?_⟩
  rw [Nat.modEq_and_modEq_iff_modEq_mul hMde |>.symm]
  have h1 : (n : ℤ) ≡ b [ZMOD (M : ℤ)] ↔ n ≡ r [MOD M] := by
    rw [← Int.natCast_modEq_iff]
    exact ⟨fun hn => (hn.trans hrb_eq.symm).trans (Int.natCast_modEq_iff.mpr hrM.symm),
      fun hn => (hn.trans (Int.natCast_modEq_iff.mpr hrM)).trans hrb_eq⟩
  have h2 : (d ∣ n ∧ e ∣ n + h) ↔ n ≡ r [MOD d * e] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hde]
    have hd_iff : d ∣ n ↔ n ≡ r [MOD d] := by
      have hrd : r ≡ 0 [MOD d] := (hrde.of_dvd (Nat.dvd_mul_right d e)).trans hr1_d
      rw [Nat.dvd_iff_mod_eq_zero]
      exact ⟨fun h0 => (show n ≡ 0 [MOD d] from h0).trans hrd.symm, fun hn => hn.trans hrd⟩
    have he_iff : e ∣ n + h ↔ n ≡ r [MOD e] := by
      have hre : r ≡ c [MOD e] := (hrde.of_dvd (Nat.dvd_mul_left e d)).trans hr1_e
      constructor
      · intro hdvd
        have hadd : n + h ≡ c + h [MOD e] := by
          change (n + h) % e = (c + h) % e
          rw [Nat.dvd_iff_mod_eq_zero.mp hdvd, hc_add]
        exact (Nat.ModEq.add_right_cancel' h hadd).trans hre.symm
      · intro hn
        have hnc : n ≡ c [MOD e] := hn.trans hre
        have hadd : n + h ≡ c + h [MOD e] := hnc.add_right h
        exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hadd hc_add)
    exact and_congr hd_iff he_iff
  exact and_congr h1 h2

private def linRoots {F : Type*} [Field F] [DecidableEq F] (u a : F) : Finset F :=
  if a = 0 then ∅ else {-u / a}

private theorem mem_linRoots {F : Type*} [Field F] [DecidableEq F] {u a k : F}
    (hn : a = 0 → u ≠ 0) : k ∈ linRoots u a ↔ u + a * k = 0 := by
  by_cases ha : a = 0
  · simp [linRoots, ha, hn ha]
  · rw [linRoots, ite_eq_right ha, Finset.mem_singleton, eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h

private def shiftedRoots {p : ℕ} [Fact p.Prime] (M d e u v : ℕ) : Finset (ZMod p) :=
  linRoots (u : ZMod p) ((M * e : ℕ) : ZMod p) ∪ linRoots (v : ZMod p) ((M * d : ℕ) : ZMod p)

private theorem shiftedRoots_props {p : ℕ} [Fact p.Prime] {M h d e u v : ℕ}
    (hrel : d * u + h = e * v) (hnd : ¬ p ∣ M * h) :
    (shiftedRoots (p := p) M d e u v).card = (if p ∣ d * e then 1 else 2) ∧
    ∀ k : ZMod p, k ∈ shiftedRoots M d e u v ↔
      (u : ZMod p) + ((M * e : ℕ) : ZMod p) * k = 0 ∨
      (v : ZMod p) + ((M * d : ℕ) : ZMod p) * k = 0 := by
  have hp : p.Prime := Fact.out
  have hM0 : (M : ZMod p) ≠ 0 := fun h0 => hnd (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff M p).mp h0) h)
  have hh0 : (h : ZMod p) ≠ 0 := fun h0 => hnd (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff h p).mp h0) M)
  have hdet : (d : ZMod p) * u + h = e * v := by
    simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hrel
  have hne (hMe : ((M * e : ℕ) : ZMod p) = 0) : (u : ZMod p) ≠ 0 := by
    have he0 : (e : ZMod p) = 0 := by
      rw [Nat.cast_mul] at hMe; exact (mul_eq_zero.mp hMe).resolve_left hM0
    intro hu; simp [he0, hu] at hdet; exact hh0 hdet
  have hnv (hMd : ((M * d : ℕ) : ZMod p) = 0) : (v : ZMod p) ≠ 0 := by
    have hd0 : (d : ZMod p) = 0 := by
      rw [Nat.cast_mul] at hMd; exact (mul_eq_zero.mp hMd).resolve_left hM0
    intro hv; simp [hd0, hv] at hdet; exact hh0 hdet
  refine ⟨?_, fun k => by simp only [shiftedRoots, mem_union, mem_linRoots hne, mem_linRoots hnv]⟩
  simp only [hp.dvd_mul, ← ZMod.natCast_eq_zero_iff]
  by_cases he : (e : ZMod p) = 0
  · have hd : (d : ZMod p) ≠ 0 := by intro hd; simp [he, hd] at hdet; exact hh0 hdet
    simp [shiftedRoots, linRoots, he, hd, hM0]
  by_cases hd : (d : ZMod p) = 0
  · simp [shiftedRoots, linRoots, he, hd, hM0]
  have hMe : ((M * e : ℕ) : ZMod p) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hM0 he
  have hMd : ((M * d : ℕ) : ZMod p) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hM0 hd
  have hne' : -(u : ZMod p) / ((M : ZMod p) * (e : ZMod p)) ≠ -(v : ZMod p) / ((M : ZMod p) * (d : ZMod p)) := by
    intro heq
    have hMe' : (M : ZMod p) * (e : ZMod p) ≠ 0 := mul_ne_zero hM0 he
    have hMd' : (M : ZMod p) * (d : ZMod p) ≠ 0 := mul_ne_zero hM0 hd
    have ht := (div_eq_div_iff hMe' hMd').mp heq
    have hMh : (M : ZMod p) * (h : ZMod p) = 0 := by linear_combination (M : ZMod p) * hdet + ht
    exact (mul_ne_zero hM0 hh0) hMh
  simp [shiftedRoots, linRoots, he, hd, hM0, hne']

/-- Forbidden residue classes for the shifted/AP parameter `k` modulo `p`.
Primes `p ∣ M * h` have NO forbidden classes (`∅`). -/
def shiftedPairBad (M h d e u v p : ℕ) : Finset ℕ :=
  if hp : p.Prime ∧ ¬ p ∣ M * h then
    let _ : Fact p.Prime := ⟨hp.1⟩
    (shiftedRoots (p := p) M d e u v).image ZMod.val
  else ∅

theorem shiftedPairBad_card {M h d e u v p : ℕ} (hrel : d * u + h = e * v) (hp : p.Prime) :
    (shiftedPairBad M h d e u v p).card =
      if p ∣ M * h then 0 else if p ∣ d * e then 1 else 2 := by
  by_cases hdiv : p ∣ M * h
  · simp [shiftedPairBad, hdiv]
  · have hcond : p.Prime ∧ ¬ p ∣ M * h := ⟨hp, hdiv⟩
    let _ : Fact p.Prime := ⟨hp⟩
    rw [shiftedPairBad, dite_eq_left hcond, ite_eq_right hdiv,
      Finset.card_image_of_injective _ (ZMod.val_injective p)]
    exact (shiftedRoots_props (p := p) hrel hdiv).1

theorem shiftedPairBad_mem {M h d e u v p : ℕ} (hrel : d * u + h = e * v)
    (hp : p.Prime) (hnd : ¬ p ∣ M * h) (k : ℤ) :
    (k % (p : ℤ)).toNat ∈ shiftedPairBad M h d e u v p ↔
      (p : ℤ) ∣ u + ((M * e : ℕ) : ℤ) * k ∨ (p : ℤ) ∣ v + ((M * d : ℕ) : ℤ) * k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcond : p.Prime ∧ ¬ p ∣ M * h := ⟨hp, hnd⟩
  have hval : (k % (p : ℤ)).toNat = (k : ZMod p).val :=
    congrArg Int.toNat (ZMod.val_intCast (n := p) k).symm
  rw [shiftedPairBad, dite_eq_left hcond, hval]
  have hm : (k : ZMod p).val ∈ (shiftedRoots (p := p) M d e u v).image ZMod.val ↔
      (k : ZMod p) ∈ shiftedRoots M d e u v := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨i, hi, he⟩ => (ZMod.val_injective p he) ▸ hi, fun hi => ⟨_, hi, rfl⟩⟩
  rw [hm, (shiftedRoots_props hrel hnd).2]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, Int.cast_mul]


end
end AllScalesEPSElliott
