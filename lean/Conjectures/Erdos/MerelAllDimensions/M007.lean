import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003
import Conjectures.Erdos.MerelAllDimensions.M005

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.NumberField.Order
section
open Module Function Real
namespace Function.HasFiniteSupport
variable {α : Type*}
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)
theorem posPart {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ (f a)⁺ :=
  hf.fun_comp (g := fun n ↦ n⁺) (by simp)
theorem abs {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ |f a| :=
  hf.fun_comp (g := fun n ↦ |n|) (by change (0 : M) ⊔ -0 = 0; simp)
end Function.HasFiniteSupport
theorem Rat.exists_intCast_eq_iff_forall_norm_le_one {x : ℚ} :
    (∃ k : ℤ, k = x) ↔ ∀ (l : ℕ) [Fact l.Prime], ‖(x : ℚ_[l])‖ ≤ 1 := by
  simp only [Padic.norm_rat_le_one_iff_padicValuation_le_one, padicValuation_le_one_iff, fact_iff,
    ← Nat.eq_one_iff_not_exists_prime_dvd]
  exact ⟨fun ⟨k, eq⟩ ↦ by simp [← eq], fun one ↦ ⟨x.num, x.den_eq_one_iff.1 one⟩⟩
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
section
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
noncomputable def IsDedekindDomain.HeightOneSpectrum.p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
noncomputable abbrev IsDedekindDomain.HeightOneSpectrum.valuationRing : ValuationSubring K := (v.valuation K).valuationSubring
theorem IsDedekindDomain.HeightOneSpectrum.eventually_mem_valuationRing (a : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a ∈ v.valuationRing :=
  (Support.finite (𝓞 K) a).subset fun v (pole : ¬v.valuation K a ≤ 1) ↦ not_le.1 pole
theorem IsDedekindDomain.HeightOneSpectrum.logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem IsDedekindDomain.HeightOneSpectrum.prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
instance IsDedekindDomain.HeightOneSpectrum.fact_prime_p : Fact v.p.Prime :=
  ⟨v.prime_p⟩
omit [NumberField K] in
theorem IsDedekindDomain.HeightOneSpectrum.natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
theorem IsDedekindDomain.HeightOneSpectrum.p_eq_iff {p : ℕ} (hp : p.Prime) : v.p = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.prime_p hp]
variable (K) in
theorem NumberField.exists_prime_above (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.p = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (p_eq_iff _ Fact.out).2 mem⟩
instance IsDedekindDomain.HeightOneSpectrum.liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal
theorem IsDedekindDomain.HeightOneSpectrum.logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]
theorem IsDedekindDomain.HeightOneSpectrum.pow_absNorm_pow_sub_mem (a : 𝓞 K) (k : ℕ) :
    a ^ Ideal.absNorm v.asIdeal ^ k - a ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card,
    FiniteField.pow_card_pow]
theorem IsDedekindDomain.HeightOneSpectrum.valuation_natCast_eq_one_iff {n : ℕ} : v.valuation K n = 1 ↔ ¬v.p ∣ n := by
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem, natCast_mem_iff]
theorem IsDedekindDomain.HeightOneSpectrum.valuation_natCast_eq_one_of_lt {j : ℕ} (pos : 0 < j) (lt : j < v.p) :
    v.valuationRing.valuation (j : K) = 1 :=
  (v.valuation K).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1
    (v.valuation_natCast_eq_one_iff.2 (Nat.not_dvd_of_pos_of_lt pos lt))
theorem IsDedekindDomain.HeightOneSpectrum.ord_natCast_of_not_dvd {n : ℕ} (hn : ¬v.p ∣ n) : v.ord (n : K) = 0 := by
  simp [ord, Valuation.ord, v.valuation_natCast_eq_one_iff.2 hn]
instance IsDedekindDomain.HeightOneSpectrum.liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
omit [NumberField K] [NumberField L] in
theorem IsDedekindDomain.HeightOneSpectrum.under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] :
    (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)
theorem IsDedekindDomain.HeightOneSpectrum.ord_algebraMap (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]
theorem IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_le_iff (x y : K) :
    w.valuation L (algebraMap K L x) ≤ w.valuation L (algebraMap K L y) ↔
      (w.under (𝓞 K)).valuation K x ≤ (w.under (𝓞 K)).valuation K y := by
  simp only [← valuation_liesOver L (w.under (𝓞 K)) w]
  exact pow_le_pow_iff_left₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne'
omit [NumberField K] [NumberField L] in
variable (L) in
theorem IsDedekindDomain.HeightOneSpectrum.bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩
variable (L) in
theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)
variable (L) in
theorem IsDedekindDomain.HeightOneSpectrum.sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _
theorem IsDedekindDomain.HeightOneSpectrum.ramificationIdx_le_finrank : w.asIdeal.ramificationIdx (𝓞 K) ≤ finrank K L := by
  grw [← (w.under (𝓞 K)).sum_ramificationIdx_mul_inertiaDeg L,
    ← Finset.single_le_sum_of_canonicallyOrdered (i := w) (by simp)]
  exact Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos ..)
variable (L) in
theorem NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]
variable (L) in
theorem NumberField.finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite :=
  hS.preimage' fun v _ ↦ v.finite_setOf_under_eq L
omit [NumberField K] [NumberField L] in
variable (L) in
theorem NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left
instance NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))
omit [NumberField K] [NumberField L] in
@[simp] theorem IsDedekindDomain.HeightOneSpectrum.p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]
theorem IsDedekindDomain.HeightOneSpectrum.ord_eq_padicValRat (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.ord x = padicValRat v.p x := by
  have equiv : (v.valuation ℚ).IsEquiv (Rat.padicValuation v.p) := by
    simp [Valuation.isEquiv_iff_val_le_one, Rat.valuation_le_one_iff_den,
      Rat.padicValuation_le_one_iff, natCast_mem_iff]
  obtain ⟨t, -, ht⟩ := v.exists_ord_eq ℚ 1
  rw [ord, equiv.eq_of_ord_eq_one ht (ϖ := (v.p : ℚ)) (by simp [Valuation.ord])]
  by_cases zero : x = 0 <;> simp [Valuation.ord, Rat.padicValuation, zero]
theorem IsDedekindDomain.HeightOneSpectrum.ord_natCast (n : ℕ) :
    v.ord (n : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) * n.factorization v.p := by
  simpa [ord_eq_padicValRat, Nat.factorization_def _ v.prime_p] using
    v.ord_algebraMap (K := ℚ) n
theorem IsDedekindDomain.HeightOneSpectrum.ord_p : v.ord (v.p : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) := by
  simp [ord_natCast, v.prime_p]
theorem IsDedekindDomain.HeightOneSpectrum.ord_natCast_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) :=
  (Valuation.ord_le_ord_iff _ (mod_cast ne_zero_of_dvd_ne_zero hb hab) (mod_cast hb)).2
    (Valuation.map_natCast_le_of_dvd _ hab)
end
namespace NumberField
noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K
section PrimeAverage
variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}
@[simp] theorem primeAverage_zero : primeAverage (fun _ : HeightOneSpectrum (𝓞 K) ↦ 0) = 0 := by
  simp [primeAverage]
theorem primeAverage_add (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v + b v) = primeAverage a + primeAverage b := by
  simp only [primeAverage, add_mul]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]
@[simp] theorem primeAverage_neg : primeAverage (fun v ↦ -a v) = -primeAverage a := by
  simp only [primeAverage, neg_mul, finsum_neg_distrib, neg_div]
theorem primeAverage_sub (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v - b v) = primeAverage a - primeAverage b := by
  simpa [sub_eq_add_neg] using primeAverage_add ha hb.fun_neg
@[simp] theorem primeAverage_const_mul (c : ℝ) :
    primeAverage (fun v ↦ c * a v) = c * primeAverage a := by
  simp only [primeAverage, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le
theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]
theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  simpa [log_prod, FractionalIdeal.coeIdeal_absNorm, zpow_ne_zero, HeightOneSpectrum.ne_bot]
    using! congr(log (FractionalIdeal.absNorm $factors))
theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]
theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]
theorem primeAverage_ord_natCast (n : ℕ) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord (n : K)) = log n := by
  rw [primeAverage_ord, normalizedLogAbsNorm_natCast]
variable (L) in
theorem primeAverage_under (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K))) = primeAverage b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ b v ≠ 0 := Set.Finite.exists_finset hb
  let above (v : HeightOneSpectrum (𝓞 K)) := (v.finite_setOf_under_eq L).toFinset
  have fibre (v) : ∑ w ∈ above v, w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K)) * w.logNorm =
      finrank K L * (b v * v.logNorm) := by
    rw [mul_left_comm, ← sum_ramificationIdx_mul_logNorm L, Finset.mul_sum]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc, mul_left_comm])
  have degree_pos : 0 < finrank K L := finrank_pos
  calc _ = (∑ v ∈ S, finrank K L * (b v * v.logNorm)) / finrank ℚ L := by
        rw [primeAverage_eq_sum (S := S.biUnion above) (by simp +contextual [hS, above]),
          Finset.sum_biUnion fun _ _ _ _ ↦ by simp +contextual [above, Finset.disjoint_left]]
        simp only [fibre]
    _ = primeAverage b := by
        rw [primeAverage_eq_sum (S := S) (by simp [hS]), ← Finset.mul_sum,
          ← finrank_mul_finrank ℚ K L]
        simp [field]
variable (K) in
abbrev primesDividing (m : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.p ∣ m}
theorem finite_setOf_p_dvd {n : ℕ} (hn : n ≠ 0) : (primesDividing K n).Finite := by
  simpa [HeightOneSpectrum.valuation_natCast_eq_one_iff] using
    HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (K := K) (Nat.cast_ne_zero.2 hn)
end PrimeAverage
section TruncatedCount
variable {S T : Set (HeightOneSpectrum (𝓞 K))}
theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]
theorem finrank_mul_truncatedCount : finrank ℚ K * truncatedCount S = ∑ᶠ v ∈ S, v.logNorm :=
  mul_div_cancel₀ _ (mod_cast finrank_pos.ne')
theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]
@[simp] theorem truncatedCount_empty : truncatedCount (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 := by
  simp [truncatedCount]
theorem truncatedCount_nonneg : 0 ≤ truncatedCount S :=
  div_nonneg (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ v.logNorm_pos.le) (Nat.cast_nonneg _)
theorem truncatedCount_union_le (finite : (S ∪ T).Finite) :
    truncatedCount (S ∪ T) ≤ truncatedCount S + truncatedCount T := by
  obtain ⟨hS, hT⟩ := Set.finite_union.1 finite
  have : truncatedCount (S ∪ T) + truncatedCount (S ∩ T) = truncatedCount S + truncatedCount T := by
    simp only [truncatedCount, ← add_div, finsum_mem_union_inter hS hT]
  linarith [truncatedCount_nonneg (S := S ∩ T)]
theorem truncatedCount_le_log_of_p_dvd {n : ℕ} (hn : n ≠ 0)
    (dvd : ∀ v ∈ S, v.p ∣ n) : truncatedCount S ≤ log n := by
  have finite : S.Finite := (finite_setOf_p_dvd hn).subset dvd
  rw [truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := K)]
  refine primeAverage_mono (Set.indicator_le' (fun v hv ↦ ?_) fun v _ ↦ ?_)
    (finite.subset Set.support_indicator_subset)
    (IsDedekindDomain.HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 K) (n : K)).intCast
  · exact mod_cast (v.le_ord_iff_mem_pow (K := K) (e := 1) (Nat.cast_ne_zero.2 hn)).2
      (by simpa [v.natCast_mem_iff] using dvd v hv)
  · exact mod_cast v.ord_algebraMap_nonneg (K := K) n
theorem truncatedCount_primesDividing_le {n : ℕ} (hn : n ≠ 0) :
    truncatedCount (primesDividing K n) ≤ log n :=
  truncatedCount_le_log_of_p_dvd hn fun _ ↦ id
theorem logRadical_nonneg (x : K) : 0 ≤ logRadical x := truncatedCount_nonneg
end TruncatedCount
end NumberField
end

-- Lib.NumberField.Galois.ConjugatePrimes
section
open IsDedekindDomain NumberField
open scoped Pointwise
instance IsDedekindDomain.HeightOneSpectrum.instMulAction {R G : Type*} [CommRing R]
    [IsDedekindDomain R] [Group G] [MulSemiringAction G R] : MulAction G (HeightOneSpectrum R) where
  smul g v := ⟨g • v.asIdeal, inferInstance, by simpa using (MulAction.injective g).ne v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul G v.asIdeal)
  mul_smul g h v := HeightOneSpectrum.ext (mul_smul g h v.asIdeal)
section
namespace NumberField
end NumberField
open NumberField
variable {K L G : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Group G]
  [MulSemiringAction G L] (g : G) (w : HeightOneSpectrum (𝓞 L))
theorem NumberField.asIdeal_smul : (g • w).asIdeal = g • w.asIdeal := rfl
@[simp] theorem NumberField.p_smul : (g • w).p = w.p := by
  simp [HeightOneSpectrum.p, Ideal.ringChar_quot, asIdeal_smul]
@[simp] theorem NumberField.logNorm_smul : (g • w).logNorm = w.logNorm := by
  simp [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul, asIdeal_smul, Ideal.inertiaDeg_smul]
theorem NumberField.exists_smul_eq_of_under_eq [Finite G] [IsGaloisGroup G K L] {w w' : HeightOneSpectrum (𝓞 L)}
    (eq : w.under (𝓞 K) = w'.under (𝓞 K)) : ∃ g : G, g • w = w' :=
  (Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) G w.asIdeal w'.asIdeal
    congr(($eq).asIdeal)).imp fun _ hg => HeightOneSpectrum.ext hg.symm
open HeightOneSpectrum in
theorem IsDedekindDomain.HeightOneSpectrum.valuation_smul (x : L) :
    (g • w).valuation L (g • x) = w.valuation L x := by
  have integral (a : 𝓞 L) : (g • w).intValuation (g • a) = w.intValuation a := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    rw [intValuation_eq_exp_neg_multiplicity _ ha,
      intValuation_eq_exp_neg_multiplicity _ ((smul_ne_zero_iff_ne g).2 ha),
      ← multiplicity_map_eq (MulDistribMulAction.toMulEquiv _ g) (a := w.asIdeal)]
    simp [asIdeal_smul, Ideal.smul_closure]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  simp only [smul_div₀', map_div₀, ← algebraMap.smul', valuation_of_algebraMap, integral]
end
end

-- Lib.NumberField.Discriminant.Basic
section
open Module Function Real IsDedekindDomain
namespace NumberField
noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + log (rootDiscr K)
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable (K)
theorem log_rootDiscr : log (rootDiscr K) = log |(discr K : ℝ)| / finrank ℚ K := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs, inv_mul_eq_div]
theorem finrank_mul_log_rootDiscr : finrank ℚ K * log (rootDiscr K) = log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')
theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)
theorem log_rootDiscr_nonneg : 0 ≤ log (rootDiscr K) := by
  rw [log_rootDiscr]
  exact div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)
theorem log_rootDiscr_le_log_abs_discr : log (rootDiscr K) ≤ log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact div_le_self (log_abs_discr_nonneg K) (Nat.one_le_cast.mpr finrank_pos)
variable {K} in
theorem one_add_log_abs_discr_le {D : ℕ} (hD : (discr K).natAbs ≤ D) :
    1 + log |(discr K : ℝ)| ≤ (Nat.log 2 D + 2 : ℕ) := by
  have discr_le : |(discr K : ℝ)| ≤ exp (Nat.log 2 D + 1 : ℕ) := by
    grw [← exp_one_pow, ← exp_one_gt_two, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hD.trans (Nat.lt_pow_succ_log_self one_lt_two D).le
  grw [(log_le_iff_le_exp (by simpa using discr_ne_zero K)).2 discr_le, add_comm]
  norm_cast
@[simp] theorem log_rootDiscr_rat : log (rootDiscr ℚ) = 0 := by
  rw [rootDiscr_rat, log_one]
theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
theorem hundred_mul_finrank_le_exp : 100 * finrank ℚ K ≤ exp (logDegreeRootDiscr K) := by
  have le : (8 : ℕ) + log (finrank ℚ K) ≤ logDegreeRootDiscr K := by
    rw [logDegreeRootDiscr, Nat.cast_ofNat]
    linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
  grw [← le, exp_add, exp_log (mod_cast finrank_pos), ← exp_one_pow, ← exp_one_gt_two]
  gcongr
  norm_num
theorem logDegreeRootDiscr_rat : logDegreeRootDiscr ℚ = 8 := by
  simp [logDegreeRootDiscr]
theorem log_rootDiscr_le_logDegreeRootDiscr : log (rootDiscr K) ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)
theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)
theorem one_add_log_finrank_le : 1 + log (finrank ℚ K) ≤ finrank ℚ K := by
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 (finrank_pos (R := ℚ) (M := K)))]
noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + log (rootDiscr K)
theorem degreeDiscrError_rat (B : ℕ) : degreeDiscrError ℚ B = 1 := by
  simp [degreeDiscrError]
theorem one_add_log_pow_le_degreeDiscrError (B : ℕ) :
    (1 + log (finrank ℚ K)) ^ B ≤ degreeDiscrError K B :=
  le_add_of_nonneg_right (log_rootDiscr_nonneg K)
theorem one_le_degreeDiscrError (B : ℕ) : 1 ≤ degreeDiscrError K B :=
  (one_le_pow₀ (one_le_one_add_log_finrank K)).trans (one_add_log_pow_le_degreeDiscrError K B)
theorem degreeDiscrError_mono : Monotone (degreeDiscrError K) :=
  fun _ _ le ↦ add_le_add_left (pow_le_pow_right₀ (one_le_one_add_log_finrank K) le) _
section
variable {K} {A A' B B' : ℕ}
theorem mul_add_degreeDiscrError_mono {H : ℝ} (hH : 0 ≤ H) (hA : A ≤ A') (hB : B ≤ B') :
    A * (H + degreeDiscrError K B) ≤ A' * (H + degreeDiscrError K B') := by
  have := one_le_degreeDiscrError K B
  gcongr
  exact degreeDiscrError_mono K hB
theorem mul_degreeDiscrError_mono (hA : A ≤ A') (hB : B ≤ B') :
    A * degreeDiscrError K B ≤ A' * degreeDiscrError K B' := by
  simpa using mul_add_degreeDiscrError_mono le_rfl hA hB
end
theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [log_rootDiscr_nonneg K]
theorem degreeDiscrError_le (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B + log (rootDiscr K) := by
  grw [degreeDiscrError, one_add_log_finrank_le]
theorem degreeDiscrError_le_finrank_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + log |(discr K : ℝ)|) := by
  grw [degreeDiscrError_le, log_rootDiscr_le_log_abs_discr, mul_one_add,
    ← le_mul_of_one_le_left (log_abs_discr_nonneg K) (one_le_pow₀ (mod_cast finrank_pos))]
theorem logDegreeRootDiscr_le_mul :
    logDegreeRootDiscr K ≤ 8 * (finrank ℚ K * (1 + log |(discr K : ℝ)|)) := by
  grw [logDegreeRootDiscr_le_mul_degreeDiscrError K one_pos, degreeDiscrError_le_finrank_pow_mul,
    pow_one]
end NumberField
end

-- Lib.NumberField.Prime.CoprimeIntegers
section
open Module Real IsDedekindDomain Chebyshev
theorem Chebyshev.sq_div_ten_le_theta {y : ℝ} (hy : 100 ≤ y) : y ^ 2 / 10 ≤ θ (y ^ 2) := by
  have log_le : log y ≤ y / 7 := (log_le_iff_le_exp (by positivity)).2 <| by
    nlinarith [quadratic_le_exp_of_nonneg (x := y / 7) (by positivity)]
  have cube : y ^ 2 + 2 ≤ y ^ 3 := by nlinarith
  calc y ^ 2 / 10 ≤ (y ^ 2 - 1) * log 2 - 3 * log y - 2 * y * (2 * log y) := by
        nlinarith [log_two_gt_d9, log_two_lt_d9]
    _ ≤ θ (y ^ 2) := by
        grw [← theta_ge' (by nlinarith), cube, sqrt_sq (by linarith)]
        simp
theorem Nat.exists_coprime_mem_Ioc {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : 100 ≤ x)
    (small : Real.log N ≤ x) : ∃ n : ℕ, n.Coprime N ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  by_contra! none
  have dvd : primorial ⌊x ^ 2⌋₊ ∣ N * primorial ⌊x⌋₊ := by
    refine Finset.prod_primes_dvd _ (fun q hq ↦ (prime_of_mem_primesLE hq).prime) fun q hq ↦ ?_
    obtain ⟨le, prime⟩ := mem_primesLE.1 hq
    rw [prime.dvd_mul, prime.dvd_primorial_iff, le_floor_iff (by linarith), or_iff_not_imp_left]
    exact fun not_dvd ↦ le_of_not_gt fun lt ↦
      none q (prime.coprime_iff_not_dvd.2 not_dvd) ⟨lt, (le_floor_iff (sq_nonneg x)).1 le⟩
  have le_mul := calc x ^ 2 / 10
    _ ≤ θ (x ^ 2) := sq_div_ten_le_theta hx
    _ ≤ Real.log N + θ x := by
        grw [theta_eq_log_primorial, theta_eq_log_primorial, le_of_dvd ?_ dvd, cast_mul,
          log_mul] <;> simp [hN, pos_iff_ne_zero, primorial_ne_zero]
    _ ≤ x + (4 - 1) * x := by
        grw [small, theta_le_log4_mul_x (by linarith), log_le_sub_one_of_pos four_pos]
  nlinarith
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_isCoprime_mem_Ioc {M : 𝓞 K} (hM : M ≠ 0) {q x : ℝ} (le : house (M : K) ≤ q)
    (hx : 100 ≤ x) (small : finrank ℚ K * log q ≤ x) :
    ∃ n : ℕ, IsCoprime (n : 𝓞 K) M ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  obtain ⟨N, pos, dvd, N_le⟩ : ∃ N : ℕ, 0 < N ∧ M ∣ N ∧ N ≤ q ^ finrank ℚ K :=
    exists_dvd_natCast_le_pow hM le
  have log_le : log N ≤ x := by grw [N_le, log_pow, small]
  obtain ⟨n, coprime, mem⟩ := Nat.exists_coprime_mem_Ioc pos.ne' hx log_le
  exact ⟨n, coprime.cast.of_isCoprime_of_dvd_right dvd, mem⟩
theorem exists_p_dvd_log_le {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite) :
    ∃ N ≠ 0, (∀ v ∈ S, v.p ∣ N) ∧ log N ≤ finrank ℚ K * truncatedCount S := by
  obtain ⟨S, rfl⟩ := finite.exists_finset_coe
  have ne (v) (_ : v ∈ S) : v.asIdeal.absNorm ≠ 0 := (HeightOneSpectrum.one_lt_absNorm v).ne_bot
  refine ⟨∏ v ∈ S, v.asIdeal.absNorm, S.prod_ne_zero_iff.2 ne, fun v hv ↦
    (v.natCast_mem_iff.1 v.asIdeal.absNorm_mem).trans (S.dvd_prod_of_mem _ hv), le_of_eq ?_⟩
  rw [finrank_mul_truncatedCount, finsum_mem_coe_finset, Nat.cast_prod]
  exact log_prod (mod_cast ne)
variable (K) in
noncomputable def primesAbove (S : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  Set.Finite.toFinset (s := {v | v.p ∈ S}) <|
    (finite_setOf_p_dvd (S.sup id).factorial_ne_zero).subset fun v hv ↦
      Nat.dvd_factorial v.prime_p.pos (Finset.le_sup (f := id) hv)
@[simp] theorem mem_primesAbove {S : Finset ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesAbove K S ↔ v.p ∈ S :=
  Set.Finite.mem_toFinset _
end NumberField
end

-- Lib.NumberField.Prime.Weight
section
open NumberField IsDedekindDomain
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 K))
def normalizedLogNorm : ℝ := 𝔭.logNorm / Module.finrank ℚ K
theorem normalizedLogNorm_pos : 0 < 𝔭.normalizedLogNorm :=
  div_pos 𝔭.logNorm_pos (mod_cast Module.finrank_pos)
end IsDedekindDomain.HeightOneSpectrum
section
namespace NumberField
end NumberField
open NumberField
def NumberField.divisor (u : 𝓞 K) : HeightOneSpectrum (𝓞 K) →₀ ℝ≥0 :=
  .ofSupportFinite (fun 𝔭 => .mk (𝔭.ord (u : K)) (mod_cast 𝔭.ord_algebraMap_nonneg u))
    ((HeightOneSpectrum.hasFiniteSupport_ord (u : K)).subset fun _ => mt fun zero => by simp [zero])
variable {u v : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)}
theorem NumberField.coe_divisor : (divisor u 𝔭 : ℝ) = 𝔭.ord (u : K) := rfl
theorem NumberField.exists_divisor_eq (u : 𝓞 K) (𝔭) : ∃ e : ℕ, divisor u 𝔭 = e ∧ u ∈ 𝔭.asIdeal ^ e := by
  obtain ⟨e, order⟩ := Int.eq_ofNat_of_zero_le (𝔭.ord_algebraMap_nonneg (K := K) u)
  refine ⟨e, NNReal.eq (by simp [coe_divisor, order]), ?_⟩
  obtain rfl | ne := eq_or_ne u 0
  · exact zero_mem _
  · exact (𝔭.le_ord_iff_mem_pow ne).1 order.ge
theorem NumberField.divisor_mul (ne : u * v ≠ 0) : divisor (u * v) = divisor u + divisor v := by
  ext 𝔭
  simp [coe_divisor, Valuation.ord_mul, left_ne_zero_of_mul ne, right_ne_zero_of_mul ne]
@[simp] theorem NumberField.divisor_one : divisor (1 : 𝓞 K) = 0 :=
  Finsupp.ext fun _ => NNReal.eq (by simp [coe_divisor])
theorem NumberField.min_divisor_le_of_mem_span {m : 𝓞 K} (ne : m ≠ 0) (mem : m ∈ Ideal.span {u, v}) :
    min (divisor u 𝔭) (divisor v 𝔭) ≤ divisor m 𝔭 := by
  obtain ⟨a, ha, hu⟩ := exists_divisor_eq u 𝔭
  obtain ⟨b, hb, hv⟩ := exists_divisor_eq v 𝔭
  have mem_pow : m ∈ 𝔭.asIdeal ^ min a b := Ideal.span_le.2 (Set.pair_subset
    (Ideal.pow_le_pow_right inf_le_left hu) (Ideal.pow_le_pow_right inf_le_right hv)) mem
  rw [ha, hb, ← Nat.cast_min]
  exact (Int.cast_le (R := ℝ)).2 ((𝔭.le_ord_iff_mem_pow ne).2 mem_pow)
theorem IsCoprime.divisor_eq_zero_or (h : IsCoprime u v) (𝔭) :
    divisor u 𝔭 = 0 ∨ divisor v 𝔭 = 0 := by
  simpa using min_divisor_le_of_mem_span (𝔭 := 𝔭) one_ne_zero (Ideal.mem_span_pair.2 h)
theorem NumberField.normalizedLogAbsNorm_eq_sum_of_subset {s} (subset : (divisor u).support ⊆ s) :
    normalizedLogAbsNorm (u : K) = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 := by
  have outside (𝔭) (notMem : 𝔭 ∉ s) : (𝔭.ord (u : K) : ℝ) = 0 :=
    congrArg NNReal.toReal (Finsupp.notMem_support_iff.1 fun mem ↦ notMem (subset mem))
  rw [← primeAverage_ord, primeAverage_eq_sum outside, Finset.sum_div]
  simp [HeightOneSpectrum.normalizedLogNorm, coe_divisor, div_mul_eq_mul_div, mul_comm]
theorem NumberField.sum_normalizedLogNorm_mul_divisor_le (s) (u : 𝓞 K) :
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 ≤ normalizedLogAbsNorm (u : K) := by
  classical
  grw [normalizedLogAbsNorm_eq_sum_of_subset Finset.subset_union_right, ← s.subset_union_left]
  exact fun 𝔭 _ _ ↦ mul_nonneg 𝔭.normalizedLogNorm_pos.le (divisor u 𝔭).2
end
end
end

-- Lib.NumberField.Ideal.Count
section
open Module
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_mk0_eq_and_absNorm_le_natAbs_discr (C : ClassGroup (𝓞 K)) :
    ∃ I, ClassGroup.mk0 I = C ∧ Ideal.absNorm I.1 ≤ (discr K).natAbs := by
  obtain ⟨I, hI, norm_le⟩ := exists_ideal_in_class_of_norm_le C
  have two_mul_le := (InfinitePlace.card_add_two_mul_card_eq_rank K).le
  generalize InfinitePlace.nrComplexPlaces K = s at *
  generalize finrank ℚ K = n at *
  have factorial_le : 2 ^ s * n.factorial ≤ n ^ n := by
    obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
    grw [← Nat.factorial_mul_ascFactorial, Nat.factorial_le_pow, Nat.ascFactorial_le_pow_add,
      ← mul_assoc, ← mul_pow, show 2 * s ≤ s + r by omega, pow_add]
  have sqrt_le : √|(discr K : ℝ)| ≤ |(discr K : ℝ)| :=
    Real.sqrt_le_self_iff.2 (.inr (mod_cast Int.one_le_abs (discr_ne_zero K)))
  have pi_le : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])
  refine ⟨I, hI, (Nat.cast_le (α := ℝ)).1 ?_⟩
  calc (Ideal.absNorm I.1 : ℝ) ≤ 2 ^ s * n.factorial / n ^ n * |(discr K : ℝ)| := by
        grw [norm_le, sqrt_le, pi_le, mul_div_assoc, mul_assoc]
    _ ≤ (discr K).natAbs := by
        grw [div_le_one_of_le₀ (mod_cast factorial_le) (by positivity)]
        simp [Nat.cast_natAbs]
open IsDedekindDomain FractionalIdeal in
theorem exists_ord_sub_mem_Icc {n : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n.HasFiniteSupport) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ x ≠ (0 : K), ∀ v,
      v.ord x - n v ∈ Set.Icc 0 (v.ord (m : K)) := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K hn
  obtain ⟨J, class_eq, le⟩ := exists_mk0_eq_and_absNorm_le_natAbs_discr (.mk K (.mk0 I hI))⁻¹
  have hJ := (coeIdeal_ne_zero (K := K)).2 (nonZeroDivisors.coe_ne_zero J)
  have pos := Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨x, eq⟩ : ∃ x, coeIdeal J * I = spanSingleton _ x := by
    rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul] at class_eq
    simpa [← isPrincipal_iff] using ClassGroup.mk_eq_one_iff.1 class_eq
  have ne : x ≠ 0 := fun zero ↦ by simp [zero, hI, hJ] at eq
  refine ⟨_, ⟨pos, le⟩, x, ne, fun v ↦ ?_⟩
  rw [v.ord_eq_count x, ← eq, count_mul K v hJ hI, count_eq, add_sub_cancel_right]
  exact ⟨count_coeIdeal_nonneg K v J.1,
    v.count_le_ord (mem_coeIdeal_of_mem _ J.1.absNorm_mem) (mod_cast pos.ne')⟩
end NumberField
end

-- Lib.ValuedLattice.RealFiltration.Basic
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal
variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}
section
variable {ι : Type*} [LinearOrder ι] {s : ι → L} {a : ι}
theorem Antitone.tendsto_iff_val (hs : Antitone s) {l : Filter ι} :
    Tendsto s l (𝓝 (s a)) ↔ Tendsto (val ∘ s) l (𝓝 (val (s a))) :=
  tendsto_iff_tendsto_val fun b => (le_total a b).imp (hs ·) (hs ·)
variable [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι]
theorem Antitone.tendsto_nhdsLT_iInf {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {s : ι → L} (hs : Antitone s) (a : ι) :
    Tendsto s (𝓝[<] a) (𝓝 (⨅ b ∈ Iio a, s b)) := by
  rw [← tendsto_comp_coe_Iio_atTop, iInf_subtype']
  exact tendsto_atTop_iInf (hs.comp_monotone (Subtype.mono_coe _))
theorem Antitone.continuousWithinAt_Iio_of_iInf_le (hs : Antitone s)
    (le : ⨅ b ∈ Iio a, s b ≤ s a) : ContinuousWithinAt s (Iio a) a :=
  (hs.tendsto_nhdsLT_iInf a).trans_eq <| by rw [le.antisymm (le_iInf₂ fun _ lt => hs lt.le)]
end
theorem Antitone.countable_not_continuousAt_of_val (hs : Antitone s) :
    {a | ¬ContinuousAt s a}.Countable := by
  simpa only [ContinuousAt, hs.tendsto_iff_val] using!
    (val_mono.comp_antitone hs).countable_not_continuousAt
theorem Antitone.stronglyMeasurable_of_val (hs : Antitone s) : StronglyMeasurable s :=
  .of_countable_not_continuousAt hs.countable_not_continuousAt_of_val
section
namespace MetricLattice
end MetricLattice
open MetricLattice
noncomputable def MetricLattice.tail (s : ℝ → L) (a : ℝ) : ℝ := dist (s a) (if a ≤ 0 then ⊤ else ⊥)
theorem MetricLattice.tail_nonneg (a : ℝ) : 0 ≤ tail s a := dist_nonneg
theorem MetricLattice.tail_eq (a : ℝ) : tail s a = if a ≤ 0 then val (⊤ : L) - val (s a) else val (s a) := by
  split_ifs <;> simp [tail, dist_eq, val_bot, *]
theorem Antitone.integrable_mul_tail (hs : Antitone s) {w g : ℝ → ℝ} (hg : Integrable g)
    (R : ℝ) (le : ∀ a, R < |a| → |w a| * tail s a ≤ g a) (hw : Continuous w := by fun_prop) :
    Integrable fun a => |w a| * tail s a := by
  have measurable : StronglyMeasurable (tail s) := hs.stronglyMeasurable_of_val.dist
    (.ite measurableSet_Iic stronglyMeasurable_const stronglyMeasurable_const)
  have bounded (a) : |tail s a| ≤ |val (⊤ : L)| := by
    grind [tail_eq, val_nonneg, val_le_val_top (s a)]
  have locally : LocallyIntegrable (tail s) :=
    (locallyIntegrable_const (val (⊤ : L))).mono measurable.aestronglyMeasurable
      (.of_forall bounded)
  refine (locally.continuous_mul hw.abs).integrable_of_isBigO_cocompact
    (.of_norm_eventuallyLE ?_) (hg.integrableAtFilter _)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with a far
  simpa [abs_of_nonneg (tail_nonneg a)] using le a far
end
variable (L) in
structure RealFiltration where
  step : ℝ → L
  antitone_step : Antitone step
  continuousWithinAt_step : ∀ a, ContinuousWithinAt step (Iio a) a
  integrable_mul : Integrable fun a => |a| * tail step a
theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) : Integrable fun a => |a| * tail s a := by
  have le (a) : tail s a ≤ tail x.step a + tail y.step a := by
    have modular := val_sup_add_val_inf (x.step a) (y.step a)
    simp only [tail_eq]
    split_ifs
    · have meet : val (x.step a ⊓ y.step a) ≤ val (s a) := val_mono (between a).1
      grind [val_le_val_top]
    · have join : val (s a) ≤ val (x.step a ⊔ y.step a) := val_mono (between a).2
      grind [val_nonneg]
  exact anti.integrable_mul_tail (x.integrable_mul.fun_add y.integrable_mul) (R := 0) fun a _ => by
    grw [le, mul_add]
namespace RealFiltration
noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := anti.comp_monotone Int.ceil_mono
  continuousWithinAt_step a := (tendsto_pure_nhds s _).comp <|
    (tendsto_ceil_left_pure_ceil a).mono_left (nhdsWithin_mono a Iio_subset_Iic_self)
  integrable_mul := by
    refine (anti.comp_monotone Int.ceil_mono).integrable_mul_tail (integrable_zero ..)
      (|(m : ℝ)| + |(n : ℝ)|) fun a far => ?_
    obtain nonpos | pos := le_or_gt a 0
    · have low : ⌈a⌉ ≤ m := Int.ceil_le.2 (by grind)
      simp [tail, nonpos, eq_top_mono (anti low) top]
    · have high : n ≤ ⌈a⌉ := Int.le_ceil_iff.2 (by grind)
      simp [tail, pos.not_ge, eq_bot_mono (anti high) bot]
def mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (x : RealFiltration L)
    (f : BoundedOrderHom L L') (lipschitz : LipschitzWith 1 f) : RealFiltration L' where
  step := f ∘ x.step
  antitone_step := (OrderHomClass.mono f).comp_antitone x.antitone_step
  continuousWithinAt_step a :=
    lipschitz.continuous.continuousAt.comp_continuousWithinAt (x.continuousWithinAt_step a)
  integrable_mul := by
    have le (a) : tail (f ∘ x.step) a ≤ tail x.step a := by
      simpa [tail, apply_ite f] using
        lipschitz.dist_le_mul (x.step a) (if a ≤ 0 then ⊤ else ⊥)
    exact ((OrderHomClass.mono f).comp_antitone x.antitone_step).integrable_mul_tail
      x.integrable_mul 0 fun a _ => by grw [le]
theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp
theorem ext {x y : RealFiltration L} (h : ∀ a, x.step a = y.step a) : x = y :=
  step_injective (funext h)
theorem stronglyMeasurable_step (x : RealFiltration L) : StronglyMeasurable x.step :=
  x.antitone_step.stronglyMeasurable_of_val
theorem integrable_tail (x : RealFiltration L) : Integrable (tail x.step) := by
  simpa using x.antitone_step.integrable_mul_tail (w := 1) x.integrable_mul 1 fun a far =>
    mul_le_mul_of_nonneg_right (by simpa using far.le) (tail_nonneg a)
theorem integrable_sub_of_lipschitzWith (x y : RealFiltration L) {χ : L → ℝ} {C : ℝ≥0}
    (lipschitz : LipschitzWith C χ) : Integrable fun a => χ (x.step a) - χ (y.step a) := by
  have continuous := lipschitz.continuous
  have le (a) : dist (χ (x.step a)) (χ (y.step a)) ≤ C * (tail x.step a + tail y.step a) :=
    lipschitz.dist_le_mul_of_le (dist_triangle_right ..)
  exact ((x.integrable_tail.add y.integrable_tail).const_mul C).mono'
    (by have hx := x.stronglyMeasurable_step; have hy := y.stronglyMeasurable_step; fun_prop) (.of_forall le)
theorem tendsto_step_nhdsGT (x : RealFiltration L) (a : ℝ) :
    Tendsto x.step (𝓝[>] a) (𝓝 (⨆ b ∈ Ioi a, x.step b)) :=
  x.antitone_step.dual.tendsto_nhdsLT_iInf a
instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).sup (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩
instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).inf (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩
noncomputable instance : PartialOrder (RealFiltration L) := .lift step step_injective
noncomputable instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl
theorem le_def {x y : RealFiltration L} : x ≤ y ↔ ∀ a, x.step a ≤ y.step a := Iff.rfl
theorem step_sup (x y : RealFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
theorem step_inf (x y : RealFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem step_mem_of_ae (x : RealFiltration L) {K : Set L} (closed : IsClosed K)
    (h : ∀ᵐ a, x.step a ∈ K) (a : ℝ) : x.step a ∈ K :=
  closed.mem_of_frequently_of_tendsto ((nhdsLT_basis a).frequently_iff.2 fun _ lt =>
    ((Measure.dense_of_ae h).exists_between lt).imp fun _ => And.symm) (x.continuousWithinAt_step a)
noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl
theorem step_indicator (S : L) (a : ℝ) :
    (indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  simp [indicator, ofInt, Int.ceil_le]
noncomputable instance : Zero (RealFiltration L) := ⟨indicator ⊥⟩
theorem step_zero (a : ℝ) : (0 : RealFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ :=
  (step_indicator ⊥ a).trans (by rw [ite_self])
noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, χ (x.step a) - χ (step 0 a)
theorem lovasz_indicator (χ : L → ℝ) (S : L) : lovasz χ (indicator S) = χ S - χ ⊥ := by
  have box (a) : χ ((indicator S).step a) - χ (step 0 a) =
      (Ioc 0 1).indicator (fun _ => χ S - χ ⊥) a := by
    grind [step_indicator, step_zero, Set.indicator]
  simp [lovasz, box]
theorem lovasz_zero (χ : L → ℝ) : lovasz χ (0 : RealFiltration L) = 0 := by simp [lovasz]
theorem lovasz_mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (χ : L' → ℝ)
    (x : RealFiltration L) {f : BoundedOrderHom L L'} {lipschitz} :
    lovasz χ (x.mapLipschitz f lipschitz) = lovasz (χ ∘ f) x := by
  simp [lovasz, mapLipschitz, step_zero, apply_ite f]
noncomputable def mean (x : RealFiltration L) : ℝ := lovasz val x
@[simp] theorem mean_zero : (0 : RealFiltration L).mean = 0 := lovasz_zero val
theorem mean_sub_mean_eq_integral (x y : RealFiltration L) :
    x.mean - y.mean = ∫ a, (val (x.step a) - val (y.step a)) := by
  simp only [mean, lovasz, ← integral_sub, integrable_sub_of_lipschitzWith _ _ lipschitzWith_val,
    sub_sub_sub_cancel_right]
theorem mean_mono : Monotone (mean : RealFiltration L → ℝ) := fun x y le => by
  rw [← sub_nonneg, mean_sub_mean_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (val_mono (le a))
theorem mean_sup_add_mean_inf (x y : RealFiltration L) :
    (x ⊔ y).mean + (x ⊓ y).mean = x.mean + y.mean := by
  rw [← sub_eq_sub_iff_add_eq_add, mean_sub_mean_eq_integral, mean_sub_mean_eq_integral]
  congr with a
  exact sub_eq_sub_iff_add_eq_add.2 (val_sup_add_val_inf ..)
noncomputable instance : ValuedLattice (RealFiltration L) where
  val := mean
  val_sup_add_val_inf := mean_sup_add_mean_inf
  val_mono := mean_mono
theorem val_eq_mean (x : RealFiltration L) : val x = x.mean := rfl
theorem relVal_step_mul_le (x y : RealFiltration L) {a b : ℝ} (le : b ≤ a) :
    relVal (x.step a) (y.step b) * (a - b) ≤ relVal x y := by
  have integrable : Integrable fun c => relVal (x.step c) (y.step c) :=
    x.integrable_sub_of_lipschitzWith (x ⊓ y) lipschitzWith_val
  have below (c) (mem : c ∈ Icc b a) :
      relVal (x.step a) (y.step b) ≤ relVal (x.step c) (y.step c) :=
    relVal_mono (x.antitone_step mem.2) (y.antitone_step mem.1)
  calc _ = relVal (x.step a) (y.step b) * volume.real (Icc b a) := by simp [le]
    _ ≤ ∫ c in Icc b a, relVal (x.step c) (y.step c) := setIntegral_ge_of_const_le_real
        measurableSet_Icc measure_Icc_lt_top.ne below integrable.integrableOn
    _ ≤ ∫ c, relVal (x.step c) (y.step c) :=
        setIntegral_le_integral integrable (.of_forall fun _ => relVal_nonneg ..)
    _ = _ := (mean_sub_mean_eq_integral x (x ⊓ y)).symm
theorem le_of_relVal_nonpos {x y : RealFiltration L} (h : relVal x y ≤ 0) : x ≤ y := fun a => by
  have earlier (b) (lt : b < a) : x.step a ≤ y.step b := relVal_nonpos_iff.1 <|
    nonpos_of_mul_nonpos_left ((x.relVal_step_mul_le y lt.le).trans h) (sub_pos.2 lt)
  exact ge_of_tendsto (y.continuousWithinAt_step a) (eventually_nhdsWithin_of_forall earlier)
theorem eq_of_le_of_mean_le {x y : RealFiltration L} (h : x ≤ y) (hmean : y.mean ≤ x.mean) :
    x = y :=
  h.antisymm (le_of_relVal_nonpos ((relVal_of_ge h).trans_le (sub_nonpos.2 hmean)))
def shift (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := anti
    continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· - c)) (by fun_prop)
      fun _ lt => sub_lt_sub_right lt c
    integrable_mul := by
      refine anti.integrable_mul_tail ((x.integrable_mul.const_mul 2).comp_sub_right c) (2 * |c|)
        fun a far => ?_
      have moved : tail (x.step <| · - c) a = tail x.step (a - c) := by grind [tail]
      rw [moved, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by grind) (tail_nonneg _) }
theorem step_shift (x : RealFiltration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) :=
  rfl
theorem shift_zero (x : RealFiltration L) : x.shift 0 = x := by
  apply RealFiltration.ext
  intro a
  rw [step_shift, sub_zero]
theorem shift_shift (x : RealFiltration L) (c d : ℝ) :
    (x.shift c).shift d = x.shift (c + d) := by
  apply RealFiltration.ext
  intro a
  simp only [step_shift, sub_sub, add_comm]
theorem lovasz_shift (χ : L → ℝ) {x : RealFiltration L}
    (h : Integrable fun a => χ (x.step a) - χ (step 0 a)) (c : ℝ) :
    lovasz χ (x.shift c) = lovasz χ x + c * (χ ⊤ - χ ⊥) := by
  let f (a : ℝ) := χ (x.step a) - χ (step 0 a)
  let box (p q : ℝ) := (Ioc p q).indicator fun _ => χ ⊤ - χ ⊥
  have moved (a : ℝ) :
      χ ((x.shift c).step a) - χ (step 0 a) = f (a - c) + (box 0 c - box c 0) a := by
    grind [step_zero, step_shift, Set.indicator, Pi.sub_apply]
  have integrable (p q : ℝ) : Integrable (box p q) := by simp [box, integrable_indicator_iff]
  have gain : ∫ a, (box 0 c - box c 0) a = c * (χ ⊤ - χ ⊥) := by
    rw [integral_sub' (integrable 0 c) (integrable c 0)]
    simp [box, ← sub_mul]
  simp only [lovasz, moved]
  rw [integral_add (h.comp_sub_right c) ((integrable 0 c).sub (integrable c 0)),
    integral_sub_right_eq_self f, gain]
theorem mean_shift (x : RealFiltration L) (c : ℝ) :
    (x.shift c).mean = x.mean + c * val (⊤ : L) := by
  simpa [val_bot] using!
    lovasz_shift val (x.integrable_sub_of_lipschitzWith 0 lipschitzWith_val) c
noncomputable def const (c : ℝ) : RealFiltration L := shift 0 c
theorem step_const (c a : ℝ) : (const c : RealFiltration L).step a = if a ≤ c then ⊤ else ⊥ := by
  simp only [const, step_shift, step_zero, sub_nonpos]
theorem const_zero : (const 0 : RealFiltration L) = 0 := shift_zero 0
theorem const_mono : Monotone (const : ℝ → RealFiltration L) :=
  fun _ _ le a => antitone_step 0 (sub_le_sub_left le a)
theorem mean_const (c : ℝ) : (const c : RealFiltration L).mean = c * val (⊤ : L) := by
  simp [const, mean_shift]
theorem const_le_iff {x : RealFiltration L} {c : ℝ} : const c ≤ x ↔ x.step c = ⊤ := by
  refine ⟨fun le => by simpa [step_const] using le c, fun top a => ?_⟩
  rw [step_const]
  split_ifs with low
  · exact top.ge.trans (x.antitone_step low)
  · exact bot_le
theorem le_const_iff {x : RealFiltration L} {c : ℝ} : x ≤ const c ↔ ∀ a > c, x.step a = ⊥ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha, ← not_le])
noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := x.antitone_step (by gcongr)
      continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· / (t : ℝ)))
        (by fun_prop) fun _ lt => div_lt_div_of_pos_right lt pos
      integrable_mul := by
        simpa [tail, div_le_iff₀ pos, abs_div, ← mul_assoc, mul_div_cancel₀ _ pos.ne'] using
          (x.integrable_mul.comp_div pos.ne').const_mul t }
theorem step_smul {t : ℝ≥0} (ht : t ≠ 0) (x : RealFiltration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) :=
  congrArg (step · a) (dite_eq_right ht)
noncomputable instance : SMulWithZero ℝ≥0 (RealFiltration L) where
  zero_smul _ := dite_eq_left rfl
  smul_zero t := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact dite_eq_left rfl
    apply RealFiltration.ext
    intro a
    simp only [step_smul ht.ne', step_zero, div_le_iff₀ (NNReal.coe_pos.2 ht), zero_mul]
theorem step_le_step_smul (t : ℝ≥0) (x : RealFiltration L) (a : ℝ) :
    x.step a ≤ (t • x).step (t * a) := by
  obtain rfl | ne := eq_or_ne t 0 <;> simp [step_zero, step_smul, *]
theorem step_smul_le_step {t : ℝ≥0} {x : RealFiltration L} {a b : ℝ} (lt : t * a < b) :
    (t • x).step b ≤ x.step a := by
  obtain rfl | pos := eq_zero_or_pos t
  · simp_all [step_zero, ← not_lt]
  · rw [step_smul pos.ne']
    exact x.antitone_step ((le_div_iff₀' (mod_cast pos)).2 lt.le)
theorem lovasz_smul (χ : L → ℝ) (t : ℝ≥0) (x : RealFiltration L) :
    lovasz χ (t • x) = t * lovasz χ x := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [lovasz_zero]
  rw [lovasz, ← smul_zero t]
  simpa [lovasz, step_smul ht, -smul_zero] using
    Measure.integral_comp_div (fun a => χ (x.step a) - χ (step 0 a)) t
theorem mean_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).mean = t * x.mean :=
  lovasz_smul val t x
protected theorem smul_inf (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊓ y) = c • x ⊓ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_inf, step_smul ne]
protected theorem smul_sup (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊔ y) = c • x ⊔ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_sup, step_smul ne]
theorem smul_le_smul_of_le (t : ℝ≥0) {x y : RealFiltration L} (h : x ≤ y) : t • x ≤ t • y :=
  Monotone.of_map_inf (RealFiltration.smul_inf t) h
theorem smul_shift (t : ℝ≥0) (x : RealFiltration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [shift_zero]
  · exact ext fun _ => by simp [step_shift, step_smul ht, sub_div, ht]
theorem smul_const (t : ℝ≥0) (c : ℝ) : t • (const c : RealFiltration L) = const (t * c) := by
  rw [const, smul_shift, smul_zero, const]
variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}
def IsBounded (x : RealFiltration L) (R : ℝ) : Prop := x ∈ Icc (const (-R)) (const R)
theorem IsBounded.mono (h : x.IsBounded R) {R' : ℝ} (le : R ≤ R') : x.IsBounded R' :=
  Icc_subset_Icc (const_mono (neg_le_neg le)) (const_mono le) h
theorem IsBounded.top (h : x.IsBounded R) : ∀ a ≤ -R, x.step a = ⊤ :=
  fun _ le => const_le_iff.1 ((const_mono le).trans h.1)
theorem IsBounded.bot (h : x.IsBounded R) : ∀ a > R, x.step a = ⊥ := le_const_iff.1 h.2
theorem IsBounded.abs_mean_le (h : x.IsBounded R) : |x.mean| ≤ R * val (⊤ : L) := by
  simpa [abs_le, mean_const] using mean_mono.mapsTo_Icc h
theorem IsBounded.smul (h : x.IsBounded R) (t : ℝ≥0) : (t • x).IsBounded (t * R) := by
  rw [IsBounded, ← mul_neg, ← smul_const, ← smul_const]
  exact ⟨smul_le_smul_of_le t h.1, smul_le_smul_of_le t h.2⟩
def StepsIn (x : RealFiltration L) (𝒟 : Set L) : Prop := ∀ a, x.step a ∈ 𝒟
theorem stepsIn_zero (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) : (0 : RealFiltration L).StepsIn 𝒟 :=
  fun a => by grind [step_zero]
theorem StepsIn.shift (h : x.StepsIn 𝒟) (c : ℝ) : (x.shift c).StepsIn 𝒟 :=
  fun _ => h _
theorem StepsIn.smul (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (t : ℝ≥0) :
    (t • x).StepsIn 𝒟 := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [zero_smul] using stepsIn_zero top bot
  · exact fun a => step_smul ht x a ▸ h (a / t)
def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite
theorem StepsIn.isFinite (h : x.StepsIn 𝒟) (finite : 𝒟.Finite) : x.IsFinite :=
  finite.subset (range_subset_iff.2 h)
theorem IsFinite.exists_stepsIn (h : x.IsFinite) :
    ∃ 𝒟 : Set L, 𝒟.Finite ∧ ⊤ ∈ 𝒟 ∧ ⊥ ∈ 𝒟 ∧ x.StepsIn 𝒟 :=
  ⟨insert ⊤ (insert ⊥ (range x.step)), (h.insert ⊥).insert ⊤, by simp, by simp, by simp [StepsIn]⟩
theorem IsFinite.smul (h : x.IsFinite) (t : ℝ≥0) : (t • x).IsFinite :=
  let ⟨_, finite, top, bot, steps⟩ := h.exists_stepsIn
  (steps.smul top bot t).isFinite finite
theorem IsFinite.shift (h : x.IsFinite) (c : ℝ) : (x.shift c).IsFinite :=
  (StepsIn.shift mem_range_self c).isFinite h
noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)
theorem step_truncate (x : RealFiltration L) (R : ℝ≥0) (a : ℝ) :
    (x.truncate R).step a = if a ≤ -R then ⊤ else if a ≤ R then x.step a else ⊥ := by
  simp only [truncate, step_sup, step_inf, step_const]
  split_ifs <;> simp
theorem truncate_zero : x.truncate 0 = 0 := by simp [truncate, const_zero]
theorem isBounded_truncate (x : RealFiltration L) (R : ℝ≥0) : (x.truncate R).IsBounded R :=
  ⟨le_sup_right, sup_le inf_le_right (const_mono (neg_le_self R.2))⟩
theorem StepsIn.truncate (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (R : ℝ≥0) :
    (x.truncate R).StepsIn 𝒟 := by
  intro a
  rw [step_truncate]
  split_ifs
  exacts [top, h a, bot]
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.Lovasz
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
namespace RealFiltration
variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}
theorem IsFinite.integrable_sub (h : x.IsFinite) (χ : L → ℝ) :
    Integrable fun a => χ (x.step a) - χ (step 0 a) := by
  obtain ⟨𝒟, finite, top, bot, steps⟩ := h.exists_stepsIn
  have locally : LocallyLipschitzOn 𝒟 χ := fun S mem =>
    ⟨0, {S}, by simp [finite.isDiscrete.nhdsWithin S mem], by simp⟩
  obtain ⟨C, lipschitzOn⟩ := locally.exists_lipschitzOnWith_of_compact finite.isCompact
  obtain ⟨ψ, lipschitz, eqOn⟩ := lipschitzOn.extend_real
  simpa only [eqOn (steps _), eqOn (stepsIn_zero top bot _)] using
    x.integrable_sub_of_lipschitzWith 0 lipschitz
theorem lovasz_const_mul (c : ℝ) (χ : L → ℝ) (x : RealFiltration L) :
    lovasz (fun a => c * χ a) x = c * lovasz χ x := by
  simp only [lovasz, ← integral_const_mul, mul_sub]
namespace IsFinite
variable (fin : x.IsFinite)
include fin
theorem lovasz_sum {ι : Type*} (s : Finset ι) (χ : ι → L → ℝ) :
    lovasz (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, lovasz (χ i) x := by
  simp only [lovasz, ← integral_finsetSum s fun i _ => fin.integrable_sub (χ i),
    Finset.sum_sub_distrib]
theorem lovasz_add (χ ψ : L → ℝ) : lovasz (χ + ψ) x = lovasz χ x + lovasz ψ x := by
  simpa using! fin.lovasz_sum .univ ![χ, ψ]
theorem lovasz_mono (bot : χ ⊥ = ψ ⊥) (top : χ ⊤ = ψ ⊤) (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) :
    lovasz χ x ≤ lovasz ψ x :=
  integral_mono (fin.integrable_sub χ) (fin.integrable_sub ψ) fun a =>
    sub_le_sub (le a) (by grind [step_zero])
theorem continuous_lovasz : Continuous (lovasz · x) := by
  obtain ⟨𝒟, finite, top, bot, steps⟩ := fin.exists_stepsIn
  have finite : Finite 𝒟 := finite
  let φ : (L → ℝ) →ₗ[ℝ] ℝ := ⟨⟨(lovasz · x), fin.lovasz_add⟩, (lovasz_const_mul · · x)⟩
  let ψ := φ ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ ((↑) : 𝒟 → L)
  have factors (χ) : ψ (𝒟.domRestrict χ) = lovasz χ x := by
    simp [ψ, φ, lovasz, Function.extend_val_apply, steps _, stepsIn_zero top bot _]
  exact (ψ.continuous_on_pi.comp (Pi.continuous_domRestrict 𝒟)).congr factors
end IsFinite
variable (x y) (S : L)
noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩
theorem inner_eq_lovasz_lovasz : ⟪x, y⟫ = lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x := rfl
theorem inner_indicator_eq_lovasz_val_inf : ⟪indicator S, x⟫ = lovasz (fun U => val (S ⊓ U)) x :=
  (lovasz_indicator ..).trans (by simp [lovasz])
theorem inner_eq_lovasz : ⟪x, y⟫ = lovasz (fun S => ⟪indicator S, y⟫) x := by
  simp only [inner_eq_lovasz_lovasz x, inner_indicator_eq_lovasz_val_inf]
theorem inner_indicator_top : ⟪indicator (⊤ : L), x⟫ = x.mean := by
  simp [inner_indicator_eq_lovasz_val_inf, mean]
theorem inner_indicator_bot : ⟪indicator (⊥ : L), x⟫ = 0 := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz]
protected theorem inner_smul_left (t : ℝ≥0) : ⟪t • x, y⟫ = t * ⟪x, y⟫ := lovasz_smul ..
theorem integrable_val_inf_sub : Integrable fun a => val (S ⊓ x.step a) - val (S ⊓ step 0 a) :=
  (x.integrable_sub_of_lipschitzWith 0 (lipschitzWith_val.comp (lipschitzWith_inf S)) :)
end RealFiltration
end

-- Lib.Complex.Holomorphic.Osgood
section
open Complex Filter MeasureTheory Metric Set Topology
open scoped Real
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {U : Set E}
theorem SeveralVariables.analyticAt_integral_inv_smul {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} {g : K → F} (hg : Integrable g μ)
    {P : E → C(K, ℂ)} (hP : AnalyticAt ℂ P c) (ne : ∀ x, P c x ≠ 0) :
    AnalyticAt ℂ (fun z ↦ ∫ x, (P z x)⁻¹ • g x ∂μ) c := by
  have integrable (k : C(K, ℂ)) : Integrable (fun x ↦ k x • g x) μ :=
    hg.bdd_smul ‖k‖ k.continuous.aestronglyMeasurable (.of_forall k.norm_coe_le_norm)
  have linear : IsBoundedLinearMap ℂ fun k : C(K, ℂ) ↦ ∫ x, k x • g x ∂μ := by
    refine IsLinearMap.with_bound ⟨by simp [add_smul, integral_add, integrable],
      by simp [mul_smul, integral_smul]⟩ (∫ x, ‖g x‖ ∂μ) fun k ↦ ?_
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.norm.mul_const _) <| .of_forall fun x ↦ by
      grw [norm_smul, k.norm_coe_le_norm, mul_comm]
  have unit : IsUnit (P c) := (P c).isUnit_iff_forall_ne_zero.2 ne
  refine ((linear.toContinuousLinearMap.analyticAt _).comp
    ((analyticOnNhd_inverse _ unit).comp hP)).congr ?_
  filter_upwards [hP.continuousAt.eventually_mem (Units.isOpen.mem_nhds unit)] with z unit
  have inverse (x) : Ring.inverse (P z) x = (P z x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (have eqStep1 := Ring.inverse_mul_cancel _ unit; congr(($eqStep1) x))
  simp only [← inverse]
  rfl
omit [NormedSpace ℂ F] in
theorem SeveralVariables.torusIntegrable_of_continuousAt {n : ℕ} {f : (Fin n → ℂ) → F} {c : Fin n → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ z, (∀ j, z j ∈ sphere (c j) r) → ContinuousAt f z) :
    TorusIntegrable f c fun _ ↦ r :=
  Continuous.integrableOn_Icc <| continuous_iff_continuousAt.2 fun θ ↦
    (hf _ fun j ↦ circleMap_mem_sphere (c j) hr (θ j)).comp (f := torusMap c _)
      (Continuous.continuousAt (continuous_pi fun j ↦ by fun_prop [torusMap]))
variable [CompleteSpace F]
theorem SeveralVariables.torusIntegral_inv_prod_sub_smul {n : ℕ} {f : (Fin n → ℂ) → F} {c w : Fin n → ℂ} {r : ℝ}
    (hf : ∀ z, (∀ j, z j ∈ closedBall (c j) r) → DifferentiableAt ℂ f z)
    (hw : ∀ j, w j ∈ ball (c j) r) :
    (∯ z in T(c, fun _ ↦ r), (∏ j, (z j - w j))⁻¹ • f z) = (2 * π * I) ^ n • f w := by
  induction n with
  | zero => simp [Subsingleton.elim w c]
  | succ n ih =>
    have pos := pos_of_mem_ball (hw 0)
    have integrable : TorusIntegrable (fun z ↦ (∏ j, (z j - w j))⁻¹ • f z) c fun _ ↦ r := by
      refine torusIntegrable_of_continuousAt pos.le fun z hz ↦
        .smul (.inv₀ (Continuous.continuousAt (by fun_prop)) ?_) (hf z (hz · |>.le)).continuousAt
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦
        sub_ne_zero.2 (sphere_disjoint_ball.ne_of_mem (hz j) (hw j))
    have inner (x) (hx : x ∈ closedBall (c 0) r) :
        (∯ y in T(c ∘ Fin.succ, fun _ ↦ r), (∏ j, (y j - w j.succ))⁻¹ • f (Fin.cons x y)) =
          (2 * π * I) ^ n • f (Fin.cons x (Fin.tail w)) :=
      ih (fun y hy ↦ (hf _ (Fin.cases hx hy)).comp y (by fun_prop)) fun j ↦ hw j.succ
    have first (x) (hx : x ∈ closedBall (c 0) r) :
        DifferentiableAt ℂ (fun x ↦ f (Fin.cons x (Fin.tail w))) x :=
      (hf _ (Fin.cases hx fun j ↦ ball_subset_closedBall (hw j.succ))).comp x (by fun_prop)
    calc _ = ∮ x in C(c 0, r), (x - w 0)⁻¹ • (2 * π * I) ^ n • f (Fin.cons x (Fin.tail w)) := by
          rw [torusIntegral_succ integrable]
          refine circleIntegral.integral_congr pos.le fun x hx ↦ ?_
          rw [← inner x hx.le, ← torusIntegral_smul]
          simp [Fin.prod_univ_succ, smul_smul, mul_comm, Function.comp_def]
      _ = (2 * π * I) • (2 * π * I) ^ n • f (Fin.cons (w 0) (Fin.tail w)) :=
          DifferentiableOn.circleIntegral_sub_inv_smul
            (fun x hx ↦ (first x hx).differentiableWithinAt.const_smul _) (hw 0)
      _ = _ := by rw [Fin.cons_self_tail, smul_smul, pow_succ']
theorem SeveralVariables.analyticAt_pi_of_eventually_differentiableAt {n : ℕ} {f : (Fin n → ℂ) → F}
    {c : Fin n → ℂ} (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) : AnalyticAt ℂ f c := by
  obtain ⟨r, pos, polydisc⟩ := nhds_basis_closedBall.eventually_iff.1 hf
  simp only [closedBall_pi c pos.le, mem_univ_pi] at polydisc
  let K := Icc (0 : Fin n → ℝ) fun _ ↦ 2 * π
  let P (w : Fin n → ℂ) : C(K, ℂ) :=
    ∏ j, (.restrict K ⟨fun θ ↦ circleMap (c j) r (θ j), by fun_prop⟩ - w j • 1)
  have kernel : AnalyticAt ℂ P c := Finset.analyticAt_fun_prod _ fun j _ ↦
    analyticAt_const.sub ((analyticAt_pi_iff.1 analyticAt_id j).fun_smul analyticAt_const)
  have integrable : TorusIntegrable f c fun _ ↦ r :=
    torusIntegrable_of_continuousAt pos.le fun z hz ↦ (polydisc (hz · |>.le)).continuousAt
  have integral : AnalyticAt ℂ (fun w ↦ ∯ z in T(c, fun _ ↦ r), (∏ j, (z j - w j))⁻¹ • f z) c := by
    convert analyticAt_integral_inv_smul
      ((integrableOn_iff_comap_subtypeVal measurableSet_Icc).1 integrable.function_integrable)
      kernel (by simp [P, pos.ne', Finset.prod_eq_zero_iff]) using 2 with w
    refine (integral_subtype_comap measurableSet_Icc _).symm.trans ?_
    simp [P, torusMap, circleMap, smul_comm (_⁻¹ : ℂ)]
  have multiple : AnalyticAt ℂ ((2 * π * I) ^ n • f) c :=
    integral.congr <| eventually_of_mem (ball_mem_nhds c pos) fun w hw ↦
      torusIntegral_inv_prod_sub_smul polydisc ((dist_pi_lt_iff pos).1 hw)
  simpa using multiple.const_smul (c := ((2 * π * I) ^ n)⁻¹)
variable [FiniteDimensional ℂ E]
theorem SeveralVariables.analyticAt_iff_eventually_differentiableAt :
    AnalyticAt ℂ f c ↔ ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z := by
  refine ⟨fun h ↦ h.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt, fun h ↦ ?_⟩
  let e := (Module.finBasis ℂ E).equivFunL
  have near : Tendsto e.symm (𝓝 (e c)) (𝓝 c) := e.symm.continuous.tendsto' _ c (by simp)
  have coordinates : AnalyticAt ℂ (f ∘ e.symm) (e c) :=
    analyticAt_pi_of_eventually_differentiableAt <|
      (near.eventually h).mono fun z hz ↦ hz.comp z e.symm.differentiableAt
  simpa [Function.comp_def] using coordinates.comp (e.analyticAt c)
theorem DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) : AnalyticOnNhd ℂ f U := fun _ hc ↦
  analyticAt_iff_eventually_differentiableAt.2 (hf.eventually_differentiableAt (hU.mem_nhds hc))
theorem Differentiable.analyticAt_of_finiteDimensional (hf : Differentiable ℂ f) (z : E) :
    AnalyticAt ℂ f z :=
  analyticAt_iff_eventually_differentiableAt.2 (.of_forall hf)
theorem SeveralVariables.analyticAt_intervalIntegral {γ : ℝ → ℂ} (hγ : Continuous γ) {f : E × ℂ → F} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, AnalyticAt ℂ f (c, γ t)) :
    AnalyticAt ℂ (fun z ↦ ∫ t in a..b, f (z, γ t)) c := by
  set K := uIcc a b
  obtain ⟨V, W, hV, -, mem, path : γ '' K ⊆ W, analytic : AnalyticOnNhd ℂ f (V ×ˢ W)⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := c)) (isCompact_uIcc.image hγ)
      (isOpen_analyticAt ℂ f) (by simpa [prod_subset_iff])
  let g (z t) := f (z, γ t)
  have maps := (mapsTo_id V).prodMap (mapsTo_iff_image_subset.2 path)
  have value : ContinuousOn g.uncurry (V ×ˢ K) := analytic.continuousOn.comp (by fun_prop) maps
  have slope : ContinuousOn (fun q : E × ℝ ↦ fderiv ℂ (g · q.2) q.1) (V ×ˢ K) :=
    (analytic.contDiffOn_of_completeSpace.fderiv_left (f := f.curry) hV (n := 0)).continuousOn.comp
      (by fun_prop) maps
  have holomorphic (t) (ht : t ∈ K) : DifferentiableOn ℂ (g · t) V :=
    fun z hz ↦ (analytic (z, γ t) ⟨hz, path ⟨t, ht, rfl⟩⟩).curry_left.differentiableWithinAt
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun z hz ↦ ?_) hV c (mem rfl)
  exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (hV.mem_nhds hz) value holomorphic slope).differentiableAt.differentiableWithinAt
end
end

-- Lib.Complex.Holomorphic.Montel
section
open Asymptotics Filter Metric Set Topology
namespace SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {U : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {c : E}
def IsLocallyBoundedFamily (f : ι → E → F) (l : Filter ι) (c : E) : Prop :=
  ∃ V ∈ 𝓝 c, ∃ M : ℝ, ∀ᶠ i in l, DifferentiableOn ℂ (f i) V ∧ ∀ y ∈ V, ‖f i y‖ ≤ M
namespace IsLocallyBoundedFamily
theorem of_norm_le {b : E → ℝ} (hU : U ∈ 𝓝 c) (hb : IsBoundedUnder (· ≤ ·) (𝓝 c) b)
    (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) U ∧ ∀ y ∈ U, ‖f i y‖ ≤ b y) :
    IsLocallyBoundedFamily f l c :=
  have ⟨M, le_M⟩ := hb
  ⟨_, inter_mem hU le_M, M, hf.mono fun _ ⟨holomorphic, le⟩ ↦
    ⟨holomorphic.mono inter_subset_left, fun y hy ↦ (le y hy.1).trans hy.2⟩⟩
theorem tendsto_prod (hf : IsLocallyBoundedFamily f l c) {a : F}
    (lim : Tendsto (f · c) l (𝓝 a)) : Tendsto ↿f (l ×ˢ 𝓝 c) (𝓝 a) := by
  obtain ⟨V, hV, M, bounded⟩ := hf
  have small : Tendsto (fun q : ι × E ↦ f q.1 q.2 - f q.1 c) (l ×ˢ 𝓝 c) (𝓝 0) :=
    NormedAddGroup.tendsto_nhds_zero.2 fun ε pos ↦
      (bounded.prod_mk (eventually_norm_sub_lt F hV M pos)).mono
        fun _ ⟨⟨holomorphic, le⟩, close⟩ ↦ close _ holomorphic le
  simpa using! small.add (lim.comp tendsto_fst)
theorem tendstoLocallyUniformlyOn (hf : ∀ z ∈ U, IsLocallyBoundedFamily f l z)
    (lim : ∀ z ∈ U, Tendsto (f · z) l (𝓝 (g z))) : TendstoLocallyUniformlyOn f g l U := by
  refine tendstoLocallyUniformlyOn_iff_filter.2 fun z hz ↦ ?_
  have limit : Tendsto ↿f (l ×ˢ 𝓝 z) (𝓝 (g z)) := (hf z hz).tendsto_prod (lim z hz)
  have cauchy : UniformCauchySeqOnFilter f l (𝓝 z) := fun u hu ↦
    (limit.comp (tendsto_fst.prodMap tendsto_id)).prodMk_nhds
      (limit.comp (tendsto_snd.prodMap tendsto_id)) (nhds_le_uniformity _ hu)
  exact (cauchy.mono_right nhdsWithin_le_nhds).tendstoUniformlyOnFilter_of_tendsto
    (eventually_nhdsWithin_of_forall lim)
variable [FiniteDimensional ℂ E] [CompleteSpace F] [l.NeBot]
theorem analyticAt_of_tendsto (hf : IsLocallyBoundedFamily f l c)
    (lim : ∀ᶠ z in 𝓝 c, Tendsto (f · z) l (𝓝 (g z))) :
    AnalyticAt ℂ g c ∧ Tendsto (fun i ↦ fderiv ℂ (f i) c) l (𝓝 (fderiv ℂ g c)) := by
  obtain ⟨V, hV, M, bounded⟩ := hf
  obtain ⟨r, hr, inside⟩ :=
    nhds_basis_closedBall.eventually_iff.1 ((eventually_mem_nhds_iff.2 hV).and lim)
  have uniform : TendstoUniformlyOn f g l (closedBall c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall c r)).1 <|
      tendstoLocallyUniformlyOn (fun z hz ↦ ⟨V, (inside hz).1, M, bounded⟩) fun z hz ↦ (inside hz).2
  have holomorphic : ∀ᶠ i in l, DifferentiableOn ℂ (f i) (ball c r) :=
    bounded.mono fun i hi ↦ hi.1.mono fun z hz ↦ mem_of_mem_nhds (inside hz.out.le).1
  have lt := half_lt_self hr
  have derivatives : UniformCauchySeqOn (fun i ↦ fderiv ℂ (f i)) l (ball c (r / 2)) := by
    intro u hu
    obtain ⟨ε, hε, small⟩ := uniformity_basis_dist_le.mem_iff.1 hu
    filter_upwards [holomorphic.prod_mk holomorphic, uniform.uniformCauchySeqOn _
      (dist_mem_uniformity (mul_pos hε (sub_pos.2 lt)))] with (i, j) ⟨hi, hj⟩ close z hz
    have near : ball c r ∈ 𝓝 z := isOpen_ball.mem_nhds (hz.trans lt)
    refine small (?_ : dist _ _ ≤ ε)
    rw [dist_eq_norm, ← fderiv_sub (hi.differentiableAt near) (hj.differentiableAt near)]
    exact norm_fderiv_le_of_mem_ball (hi.sub hj)
      (fun y hy ↦ (dist_eq_norm ..).ge.trans (close y hy.out.le).le) lt le_rfl z hz
  choose! g' limit using fun z hz ↦
    cauchy_map_iff_exists_tendsto.1 (derivatives.cauchy_map (x := z) hz)
  have uniformly : TendstoUniformlyOn (fun i ↦ fderiv ℂ (f i)) g' l (ball c (r / 2)) :=
    derivatives.tendstoUniformlyOn_of_tendsto limit
  have derivative (z) (hz : z ∈ ball c (r / 2)) : HasFDerivAt g (g' z) z :=
    have near : ball c r ∈ 𝓝 z := isOpen_ball.mem_nhds (hz.trans lt)
    hasFDerivAt_of_tendstoUniformlyOnFilter
      (uniformly.tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 (isOpen_ball.mem_nhds hz)))
      ((holomorphic.prod_mk (eventually_mem_nhds_iff.2 near)).mono fun _ ⟨h, hy⟩ ↦ h.hasFDerivAt hy)
      (eventually_of_mem near fun y hy ↦ (inside hy.out.le).2)
  have centre : c ∈ ball c (r / 2) := mem_ball_self (half_pos hr)
  refine ⟨?_, (derivative c centre).fderiv ▸ limit c centre⟩
  exact analyticAt_iff_eventually_differentiableAt.2
    ((isOpen_ball.eventually_mem centre).mono fun z hz ↦ (derivative z hz).differentiableAt)
end IsLocallyBoundedFamily
variable [FiniteDimensional ℂ E]
theorem exists_analyticOnNhd_tendstoLocallyUniformlyOn [FiniteDimensional ℂ F]
    {𝒰 : Ultrafilter ι} (hf : ∀ z ∈ U, IsLocallyBoundedFamily f 𝒰 z) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ TendstoLocallyUniformlyOn f g 𝒰 U := by
  let g (y) := limUnder 𝒰 (f · y)
  have lim (z) (hz : z ∈ U) : ∀ᶠ y in 𝓝 z, Tendsto (f · y) 𝒰 (𝓝 (g y)) :=
    have ⟨V, hV, M, hM⟩ := hf z hz
    eventually_of_mem hV fun y hy ↦ 𝒰.tendsto_limUnder_of_norm_le (hM.mono fun _ hi ↦ hi.2 y hy)
  exact ⟨g, fun z hz ↦ ((hf z hz).analyticAt_of_tendsto (lim z hz)).1,
    IsLocallyBoundedFamily.tendstoLocallyUniformlyOn hf fun z hz ↦ (lim z hz).self_of_nhds⟩
variable [CompleteSpace F] {b : E → ℝ}
theorem analyticAt_tsum (hU : U ∈ 𝓝 c) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ContinuousOn b U)
    (le : ∀ z ∈ U, ∀ S : Finset ι, ∑ i ∈ S, ‖f i z‖ ≤ b z) : AnalyticAt ℂ (∑' i, f i ·) c ∧
      ∀ v, HasSum (fun i ↦ fderiv ℂ (f i) c v) (fderiv ℂ (∑' i, f i ·) c v) := by
  let s (S : Finset ι) (z) := ∑ i ∈ S, f i z
  have bounded : IsLocallyBoundedFamily s atTop c :=
    .of_norm_le hU (hb.continuousAt hU).isBoundedUnder_le <| .of_forall fun S ↦
      ⟨.fun_sum fun i _ ↦ hf i, fun y hy ↦ (norm_sum_le ..).trans (le y hy S)⟩
  have lim (z) (hz : z ∈ U) : Tendsto (s · z) atTop (𝓝 (∑' i, f i z)) :=
    (summable_of_sum_le (fun _ ↦ norm_nonneg _) (le z hz)).of_norm.hasSum
  have termwise (S) : fderiv ℂ (s S) c = ∑ i ∈ S, fderiv ℂ (f i) c :=
    fderiv_fun_sum fun i _ ↦ (hf i).differentiableAt hU
  obtain ⟨analytic, limit⟩ := bounded.analyticAt_of_tendsto (eventually_of_mem hU lim)
  exact ⟨analytic, fun v ↦ (ContinuousLinearMap.apply ℂ F v).hasSum (limit.congr termwise)⟩
end SeveralVariables
end

-- Lib.Complex.Holomorphic.VanishingOrder
section
open Topology Filter Asymptotics Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]
def VanishesToOrder (g : E → F) (p : E) (t : ℕ) (l : Filter E := 𝓝 p) : Prop :=
  g =O[l] fun z => ‖z - p‖ ^ t
theorem AnalyticAt.vanishesToOrder_zero {g : E → ℂ} {p : E} (hg : AnalyticAt ℂ g p) :
    VanishesToOrder g p 0 := by
  simpa [VanishesToOrder] using hg.continuousAt.isBigO_one ℝ
theorem VanishesToOrder.comp {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q] {g : Q → ℂ}
    {φ : P → Q} {p : P} {t : ℕ} {l l'} (order : VanishesToOrder g (φ p) t l')
    (maps : Tendsto φ l l') (stretch : (φ · - φ p) =O[l] (· - p)) :
    VanishesToOrder (g ∘ φ) p t l :=
  (order.comp_tendsto maps).trans (stretch.norm_norm.pow t)
theorem VanishesToOrder.norm_le {g : E → F} {p z : E} {t : ℕ} {R M : ℝ} (hg : VanishesToOrder g p t)
    (differentiable : DifferentiableOn ℂ g (ball p R)) (bound : ∀ w ∈ ball p R, ‖g w‖ ≤ M)
    (hz : z ∈ ball p R) : ‖g z‖ ≤ M * (‖z - p‖ / R) ^ t := by
  cases t with
  | zero => simpa using bound z hz
  | succ n =>
    have value : g p = 0 := IsBigO.eq_zero_of_norm_pow hg n.succ_ne_zero
    have mapsTo : Set.MapsTo g (ball p R) (closedBall (g p) M) := fun w hw => by
      simpa [value] using bound w hw
    have littleO : (g · - g p) =o[𝓝 p] fun w => ‖w - p‖ ^ n := by
      simpa [value] using IsBigO.trans_isLittleO hg (isLittleO_pow_sub_pow_sub p n.lt_succ_self)
    simpa [value, dist_eq_norm] using
      Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO differentiable mapsTo littleO hz
open MvPolynomial in
theorem AnalyticAt.exists_vanishesToOrder_sub_eval {σ : Type*} [Fintype σ] {f : (σ → ℂ) → ℂ}
    {p : σ → ℂ} (hf : AnalyticAt ℂ f p) (t : ℕ) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ t ∧ VanishesToOrder (fun z ↦ f z - P.eval z) p
    (t + 1) := by
  classical
  obtain ⟨a, ha⟩ := hf
  let P := ∑ k ∈ .range (t + 1), ∑ j : Fin k →
      σ, a k (fun i ↦ Pi.single (j i) 1) • ∏ i, (X (j i) - C (p (j i)))
  have eval_eq (z) : P.eval z = a.partialSum (t + 1) (z - p) := by
    conv_rhs => rw [FormalMultilinearSeries.partialSum, pi_eq_sum_univ' (z - p)]
    simp [P, ContinuousMultilinearMap.map_sum, ContinuousMultilinearMap.map_smul_univ, mul_comm]
  refine ⟨P, totalDegree_finsetSum_le fun k hk ↦ totalDegree_finsetSum_le fun j _ ↦ ?_, ?_⟩
  · grw [totalDegree_smul_le, totalDegree_finsetProd, totalDegree_sub_C_le]
    simpa using hk
  · have remainder : (fun y ↦ f (p + y) - a.partialSum (t + 1) y) =O[𝓝 0] (‖·‖ ^ (t + 1)) :=
      ha.isBigO_sub_partialSum_pow (t + 1)
    have shift : Tendsto (· - p) (𝓝 p) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simpa [eval_eq, Function.comp_def] using! remainder.comp_tendsto shift
end

-- Lib.Complex.Plurisubharmonic.Defs
section
open Filter Topology
namespace SeveralVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
structure TouchesFromAbove (φ : E → ℝ) (w : E → EReal) (z : E) : Prop where
  contDiffAt : ContDiffAt ℝ 2 φ z
  eventually_le : ∀ᶠ y in 𝓝 z, w y ≤ φ y
  eq : w z = φ z
def LaplacianGE (u : ℂ → EReal) (c : ℝ) : Prop :=
  ∀ φ, TouchesFromAbove φ u 0 → c ≤ leviFormDiag φ 0 1
structure PlurisubharmonicAt (w : E → EReal) (z : E) : Prop where
  upperSemicontinuousAt : UpperSemicontinuousAt w z
  ne_top : w z ≠ ⊤
  laplacianGE : ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = z → LaplacianGE (w ∘ γ) 0
def PlurisubharmonicOn (w : E → EReal) (U : Set E) : Prop :=
  ∀ z ∈ U, PlurisubharmonicAt w z
end SeveralVariables
end

-- Lib.Complex.RiemannDomain.Defs
alias Up0221_fderiv := fderiv
section
open Set
structure RiemannDomain (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] where
  toFun : X → E
  isLocalHomeomorph : IsLocalHomeomorph toFun
namespace RiemannDomain
section Topology
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
instance : CoeFun (RiemannDomain X E) fun _ ↦ X → E := ⟨toFun⟩
noncomputable def sheet (p : RiemannDomain X E) (x : X) : OpenPartialHomeomorph E X :=
  p.isLocalHomeomorph.localInverseAt x
end Topology
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] (p : RiemannDomain X E)
def Analytic (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : X → F) : Prop :=
  ∀ x, AnalyticAt 𝕜 (f ∘ p.sheet x) (p x)
abbrev Holomorphic [NormedSpace ℂ F] (f : X → F) : Prop := p.Analytic ℂ f
noncomputable def fderiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : X → F) (x : X) : E →L[𝕜] F :=
  Up0221_fderiv 𝕜 (f ∘ p.sheet x) (p x)
def Plurisubharmonic (w : X → EReal) : Prop :=
  ∀ x, SeveralVariables.PlurisubharmonicAt (w ∘ p.sheet x) (p x)
end RiemannDomain
end

-- Lib.Complex.Levi.Calculus
section
open Complex Filter Topology
section
variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f : V → W} {z : V}
theorem ContDiffAt.differentiableAt_fderiv (hf : ContDiffAt 𝕜 2 f z) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
theorem ContDiffAt.fderiv_directional (hf : ContDiffAt 𝕜 2 f z) (v w : V) :
    fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y w) z v = fderiv 𝕜 (fderiv 𝕜 f) z v w := by
  simp [fderiv_clm_apply hf.differentiableAt_fderiv]
theorem ContDiffAt.fderiv_fderiv_comp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {g : X → V} {x : X} (hf : ContDiffAt 𝕜 2 f (g x)) (hg : ContDiffAt 𝕜 2 g x) (v w : X) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ g)) x v w = fderiv 𝕜 f (g x) (fderiv 𝕜 (fderiv 𝕜 g) x v w) +
      fderiv 𝕜 (fderiv 𝕜 f) (g x) (fderiv 𝕜 g x v) (fderiv 𝕜 g x w) := by
  have hchain : fderiv 𝕜 (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜 f ∘ g) y ∘L fderiv 𝕜 g y := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with y hfy hgy
    exact fderiv_comp y (hfy.differentiableAt two_ne_zero) (hgy.differentiableAt two_ne_zero)
  have hdg := hg.differentiableAt two_ne_zero
  rw [hchain.fderiv_eq, fderiv_clm_comp (hf.differentiableAt_fderiv.comp x hdg)
    hg.differentiableAt_fderiv, fderiv_comp x hf.differentiableAt_fderiv hdg]
  simp
end
namespace SeveralVariables
variable {E E' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : E → X} {φ ψ : E → ℝ} {z : E}
theorem leviFormDiag_smul_right (φ : E → ℝ) (z : E) (c : ℂ) (v : E) :
    leviFormDiag φ z (c • v) = ‖c‖ ^ 2 * leviFormDiag φ z v := by
  have expand (w : E) : c • w = c.re • w + c.im • I • w := by
    rw [← coe_smul, ← coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [leviFormDiag_apply, smul_comm I c, expand, expand, Complex.sq_norm, normSq_apply]
  simp [leviFormDiag_apply, smul_smul I I]
  ring
theorem leviFormDiag_congr (h : φ =ᶠ[𝓝 z] ψ) (v : E) : leviFormDiag φ z v = leviFormDiag ψ z v := by
  simp only [leviFormDiag_apply, h.fderiv.fderiv_eq]
@[simp] theorem leviFormDiag_const (c : ℝ) (z v : E) : leviFormDiag (fun _ ↦ c) z v = 0 := by
  simp [leviFormDiag_apply]
@[simp] theorem leviFormDiag_add_const (φ : E → ℝ) (c : ℝ) (z v : E) :
    leviFormDiag (fun y ↦ φ y + c) z v = leviFormDiag φ z v := by
  simp only [leviFormDiag_apply,
    funext fun y ↦ fderiv_add_const (𝕜 := ℝ) (f := φ) (x := y) c]
theorem leviFormDiag_comp_add_right (φ : E → ℝ) (a z : E) :
    leviFormDiag (fun y ↦ φ (y + a)) z = leviFormDiag φ (z + a) := by
  simp [leviFormDiag, ← fderiv_comp_add_right]
theorem leviFormDiag_clm_comp (ℓ : X →L[ℝ] Y) (hF : ContDiffAt ℝ 2 F z) (v) :
    leviFormDiag (ℓ ∘ F) z v = ℓ (leviFormDiag F z v) := by
  have linear : fderiv ℝ ℓ = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
  simp [leviFormDiag_apply, ℓ.contDiff.contDiffAt.fderiv_fderiv_comp_apply hF, linear]
theorem leviFormDiag_add (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y + ψ y) z v = leviFormDiag φ z v + leviFormDiag ψ z v := by
  have first : fderiv ℝ (fun y ↦ φ y + ψ y) =ᶠ[𝓝 z] fderiv ℝ φ + fderiv ℝ ψ := by
    filter_upwards [hφ.eventually (by simp), hψ.eventually (by simp)] with y hφy hψy
    exact fderiv_add (hφy.differentiableAt two_ne_zero) (hψy.differentiableAt two_ne_zero)
  simp [leviFormDiag_apply, first.fderiv_eq,
    fderiv_add hφ.differentiableAt_fderiv hψ.differentiableAt_fderiv]
  ring
theorem leviFormDiag_sub (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y - ψ y) z v = leviFormDiag φ z v - leviFormDiag ψ z v := by
  rw [eq_sub_iff_add_eq, ← leviFormDiag_add (hφ.sub hψ) hψ]
  simp only [sub_add_cancel]
theorem leviFormDiag_const_mul (c : ℝ) (φ : E → ℝ) (z v : E) :
    leviFormDiag (fun y ↦ c * φ y) z v = c * leviFormDiag φ z v := by
  change leviFormDiag (c • φ) z v = c * leviFormDiag φ z v
  have eq : fderiv ℝ (c • fderiv ℝ φ) = c • fderiv ℝ (fderiv ℝ φ) :=
    fderiv_const_smul_field (f := fderiv ℝ φ) c
  simp only [leviFormDiag_apply, fderiv_const_smul_field (f := φ), eq, Pi.smul_apply, smul_apply,
    smul_eq_mul]
  ring
theorem leviFormDiag_quadratic (c : ℝ) (g : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) (a z v : E) :
    leviFormDiag (fun y ↦ c + g (y - a) + A (y - a) (y - a) / 2) z v =
      (A v v + A (I • v) (I • v)) / 4 := by
  simp (disch := fun_prop) [leviFormDiag_apply, ← ContDiffAt.fderiv_directional, fderiv_fun_add,
    fderiv_fun_sub, fderiv_clm_apply, div_eq_inv_mul, fderiv_const_mul]
  ring
theorem leviFormDiag_comp_left {χ : ℝ → ℝ} (hχ : ContDiffAt ℝ 2 χ (φ z)) (hφ : ContDiffAt ℝ 2 φ z)
    (v : E) :
    leviFormDiag (fun y ↦ χ (φ y)) z v = deriv χ (φ z) * leviFormDiag φ z v +
      deriv (deriv χ) (φ z) * (fderiv ℝ φ z v ^ 2 + fderiv ℝ φ z (I • v) ^ 2) / 4 := by
  have second (a b : ℝ) : fderiv ℝ (fderiv ℝ χ) (φ z) a b = deriv (deriv χ) (φ z) * a * b := by
    rw [← hχ.fderiv_directional]
    simp
    ring
  rw [← Function.comp_def χ φ]
  simp only [leviFormDiag_apply, hχ.fderiv_fderiv_comp_apply hφ, second,
    fderiv_eq_deriv_mul]
  ring
theorem leviFormDiag_comp_right [CompleteSpace E] {g : E' → E} {z : E'}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : AnalyticAt ℂ g z) (v : E') :
    leviFormDiag (φ ∘ g) z v = leviFormDiag φ (g z) (fderiv ℂ g z v) := by
  replace hg : ContDiffAt ℂ 2 g z := hg.contDiffAt
  have first (u : E') : fderiv ℝ g z u = fderiv ℂ g z u := by
    simp [(hg.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  have second (u : E') : fderiv ℝ (fderiv ℝ g) z u u = fderiv ℂ (fderiv ℂ g) z u u := by
    simpa [iteratedFDeriv_two_apply] using
      (have eqStep1 := hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ) (n := 2); congr(($eqStep1) ![u, u])).symm
  have cancel : fderiv ℝ (fderiv ℝ g) z (I • v) (I • v) = -fderiv ℝ (fderiv ℝ g) z v v := by
    simp [second, smul_smul]
  simp only [leviFormDiag_apply, hφ.fderiv_fderiv_comp_apply (hg.restrict_scalars ℝ),
    cancel, first, (fderiv ℂ g z).map_smul, map_neg]
  ring
theorem leviFormDiag_comp_line [CompleteSpace E] (hφ : ContDiffAt ℝ 2 φ z) (v : E) :
    leviFormDiag (fun t : ℂ ↦ φ (z + t • v)) 0 1 = leviFormDiag φ z v := by
  let line (t : ℂ) := z + t • v
  have pullback : leviFormDiag (φ ∘ line) 0 1 = leviFormDiag φ (line 0) (fderiv ℂ line 0 1) :=
    leviFormDiag_comp_right (by simpa [line]) (by fun_prop) 1
  exact pullback.trans (by simp [line, deriv_smul_const])
section Operator
open scoped ContDiff
variable (hF : ContDiffAt ℝ ω F z)
include hF
theorem contDiffAt_leviFormDiag (v) : ContDiffAt ℝ ω (leviFormDiag F · v) z := by
  have := (hF.fderiv_right le_top).fderiv_right (m := ω) le_top
  simp only [leviFormDiag_apply]
  fun_prop
set_option maxHeartbeats 650000 in
theorem leviFormDiag_comm (u v) :
    leviFormDiag (leviFormDiag F · v) z u = leviFormDiag (leviFormDiag F · u) z v := by
  let H := fderiv ℝ (fderiv ℝ F)
  have symm (a b) : fderiv ℝ (fderiv ℝ H) z a a b b = fderiv ℝ (fderiv ℝ H) z b b a a := by
    simpa [H, iteratedFDeriv_succ_apply_right, Fin.init] using!
      hF.iteratedFDeriv_comp_perm ![b, b, a, a] Fin.revPerm
  let twice (v : E) := ContinuousLinearMap.apply ℝ X v ∘L .apply ℝ _ v
  let L (v) := (4⁻¹ : ℝ) • (twice v + twice (I • v))
  have expand (u v) : leviFormDiag (leviFormDiag F · v) z u = L v (leviFormDiag H z u) := by
    have form : (fun w => leviFormDiag F w v) = L v ∘ H := by
      funext w
      simp [leviFormDiag_apply, H, L, twice]
    rw [form]
    have hH : ContDiffAt ℝ 2 H z :=
      (hF.fderiv_right (m := ω) le_top).fderiv_right le_top
    have lin : fderiv ℝ (L v) = fun _ ↦ L v := funext fun _ ↦ (L v).fderiv
    simp [leviFormDiag_apply, (L v).contDiff.contDiffAt.fderiv_fderiv_comp_apply hH, lin]
  rw [expand, expand]
  simp [L, twice, leviFormDiag_apply, symm v, symm (I • v)]
  abel
end Operator
theorem continuousAt_leviFormDiag {X : Type*} [TopologicalSpace X] {y v : X → E} {x : X}
    (hφ : ContDiffAt ℝ 2 φ (y x)) (hy : ContinuousAt y x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t ↦ leviFormDiag φ (y t) (v t)) x := by
  have hessian : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) (y x) :=
    (hφ.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
  simp only [leviFormDiag_apply]
  fun_prop
theorem leviFormDiag_nonneg_of_isLocalMin (hφ : ContDiffAt ℝ 2 φ z) (h : IsLocalMin φ z) (v : E) :
    0 ≤ leviFormDiag φ z v := by
  have second (w : E) : 0 ≤ fderiv ℝ (fderiv ℝ φ) z w w := by
    let line (t : ℝ) := z + t • w
    obtain ⟨smooth, min⟩ : ContDiffAt ℝ 2 φ (line 0) ∧ IsLocalMin φ (line 0) := by
      simpa [line] using ⟨hφ, h⟩
    have eq : deriv (deriv (φ ∘ line)) 0 = fderiv ℝ (fderiv ℝ φ) z w w := by
      simpa [line, h.fderiv_eq_zero, deriv_smul_const, iteratedDeriv_succ, iteratedFDeriv_two_apply]
        using iteratedDeriv_vcomp_two smooth (by fun_prop)
    replace min : IsLocalMin (φ ∘ line) 0 := min.comp_continuous (by fun_prop)
    by_contra! neg
    have constant : φ ∘ line =ᶠ[𝓝 0] fun _ ↦ φ (line 0) := EventuallyLE.antisymm
      (isLocalMax_of_deriv_deriv_neg (eq.trans_lt neg) min.deriv_eq_zero
        (smooth.continuousAt.comp (by fun_prop))) min
    simp [← eq, constant.deriv.deriv_eq] at neg
  rw [leviFormDiag_apply, smul_eq_mul]
  linarith [second v, second (I • v)]
end SeveralVariables
end

-- Lib.Complex.Levi.Holomorphic
section
open Complex Filter Topology InnerProductSpace Laplacian
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {z : E}
theorem AnalyticAt.contDiffAt_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ Real.log ‖f y‖) z :=
  ((hf.contDiffAt.restrict_scalars ℝ).norm ℂ hz).log (norm_ne_zero_iff.2 hz)
omit [CompleteSpace F] in
theorem SeveralVariables.leviFormDiag_norm_sq_id (w u : F) : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = ‖u‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ F
  let A : F →L[ℝ] F →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have diag (v : F) : A v v = 2 * ‖v‖ ^ 2 := congrArg (2 * ·) (real_inner_self_eq_norm_sq v)
  have levi : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = (2 * ‖u‖ ^ 2 + 2 * ‖u‖ ^ 2) / 4 := by
    simpa [diag, norm_smul] using leviFormDiag_quadratic 0 0 A 0 w u
  linarith
theorem SeveralVariables.leviFormDiag_norm_sq {f : E → F} (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (fun y ↦ ‖f y‖ ^ 2) z v = ‖fderiv ℂ f z v‖ ^ 2 :=
  (leviFormDiag_comp_right (contDiff_norm_sq ℂ).contDiffAt hf v).trans (leviFormDiag_norm_sq_id _ _)
theorem InnerProductSpace.HarmonicAt.leviFormDiag_eq_zero {h : ℂ → ℝ} {t : ℂ}
    (hh : HarmonicAt h t) (c : ℂ) : leviFormDiag h t c = 0 := by
  have laplacian : leviFormDiag h t 1 = 4⁻¹ * Δ h t := by
    simp [leviFormDiag_apply, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      -smul_add]
  simpa [laplacian, hh.2.eq_of_nhds] using leviFormDiag_smul_right h t c 1
theorem SeveralVariables.leviFormDiag_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) (v : E) :
    leviFormDiag (fun y ↦ Real.log ‖f y‖) z v = 0 :=
  have harmonic : HarmonicAt (Real.log ‖·‖) (f z) := analyticAt_id.harmonicAt_log_norm hz
  (leviFormDiag_comp_right harmonic.1 hf v).trans (harmonic.leviFormDiag_eq_zero _)
theorem HasFDerivAt.differentiableAt_sub_I_mul {φ ψ : E → ℝ} {θ θ' : E →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ θ z) (hψ : HasFDerivAt ψ θ' z) (conjugate : ∀ w, θ' w = θ (I • w)) :
    DifferentiableAt ℂ (fun y ↦ φ y - I * ψ y) z := by
  have real := (ofRealCLM.hasFDerivAt.comp z hφ).sub ((ofRealCLM.hasFDerivAt.comp z hψ).const_mul I)
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := StrongDual.extendRCLike θ) real
    (by ext w; simp [conjugate, StrongDual.extendRCLike_apply])).differentiableAt
end
end

-- Lib.Complex.Uniformization.Descent
section
open Complex Filter Function Set Topology
theorem Complex.eventually_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a : ℂ} (h : ∀ᶠ t in 𝓝 a, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 a, f t = f a := by
  obtain ⟨r, pos, rest⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds a pos] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
    (fun t ht ↦ (rest t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (rest t ht).deriv)
    ht (Metric.mem_ball_self pos)
theorem AnalyticAt.of_comp_of_nhds_le {χ g : ℂ → ℂ} {z : ℂ} (hχ : AnalyticAt ℂ χ z)
    (onto : 𝓝 (χ z) ≤ map χ (𝓝 z)) (comp : AnalyticAt ℂ (g ∘ χ) z) : AnalyticAt ℂ g (χ z) := by
  have continuous : ContinuousAt g (χ z) := .mono_left (tendsto_map' comp.continuousAt) onto
  have varies : ¬∀ᶠ x in 𝓝 z, χ x = χ z :=
    fun eq ↦ infinite_of_mem_nhds (χ z) (onto eq) (finite_singleton (χ z))
  have regular : ∀ᶠ x in 𝓝[≠] z, deriv χ x ≠ 0 :=
    hχ.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun zero ↦ varies <|
      eventually_eq_of_hasDerivAt_zero <| (zero.and hχ.eventually_analyticAt).mono
        fun _ ⟨eq, hx⟩ ↦ eq ▸ hx.differentiableAt.hasDerivAt
  have off : ∀ᶠ x in 𝓝 z, χ x ≠ χ z → DifferentiableAt ℂ g (χ x) := by
    filter_upwards [eventually_nhdsWithin_iff.1 regular, hχ.eventually_analyticAt,
      comp.eventually_analyticAt] with x regular hx comp ne
    exact ((analyticAt_comp_iff_of_deriv_ne_zero hx
      (regular (ne_of_apply_ne χ ne))).1 comp).differentiableAt
  exact analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_iff.2 (onto off)) continuous
end

-- Lib.Complex.Holomorphic.Division
section
open AffineMap MeasureTheory Metric Set
namespace SeveralVariables
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Ω : Set E} {f : E → W} {c z : E}
variable (f c z) in
noncomputable def meanFDeriv : E →L[ℂ] W := ∫ t in (0 : ℝ)..1, fderiv ℂ f (lineMap c z t)
theorem norm_meanFDeriv_le {C : ℝ} (le : ∀ x ∈ segment ℝ c z, ‖fderiv ℂ f x‖ ≤ C) :
    ‖meanFDeriv f c z‖ ≤ C := by
  simpa using! intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := 1) fun t ht ↦ le _ ((segment_eq_image_lineMap ..).ge ⟨t, by grind, rfl⟩)
variable [CompleteSpace W] (convex : Convex ℝ Ω) (hf : AnalyticOnNhd ℂ f Ω)
include convex hf
theorem analyticOnNhd_meanFDeriv [FiniteDimensional ℂ E] :
    AnalyticOnNhd ℂ (meanFDeriv f).uncurry (Ω ×ˢ Ω) := by
  intro (c, z) ⟨hc, hz⟩
  let γ : (E × E) × ℂ → E := fun ((c, z), t) ↦ lineMap c z t
  have analytic (t : ℝ) (ht : t ∈ uIcc 0 1) : AnalyticAt ℂ (fderiv ℂ f ∘ γ) ((c, z), t) :=
    (hf.fderiv _
      (by simpa [γ, lineMap_apply] using convex.lineMap_mem hc hz (by simpa using ht))).comp
      (ContDiffAt.analyticAt (by fun_prop))
  simpa [γ, lineMap_apply] using! analyticAt_intervalIntegral Complex.continuous_ofReal analytic
theorem eq_add_meanFDeriv (hc : c ∈ Ω) (hz : z ∈ Ω) :
    f z = f c + meanFDeriv f c z (z - c) := by
  let γ : ℝ → E := lineMap c z
  have mem (t) (ht : t ∈ uIcc 0 1) : γ t ∈ Ω := convex.lineMap_mem hc hz (by simpa using ht)
  have derivative (t) (ht : t ∈ uIcc 0 1) : HasDerivAt (f ∘ γ) (fderiv ℂ f (γ t) (z - c)) t :=
    ((hf _ (mem t ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      hasDerivAt_lineMap
  have continuous : ContinuousOn (fun t ↦ fderiv ℂ f (γ t)) (uIcc 0 1) :=
    hf.fderiv.continuousOn.comp (by fun_prop) mem
  rw [meanFDeriv, ContinuousLinearMap.intervalIntegral_apply continuous.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt derivative
      (continuous.clm_apply continuousOn_const).intervalIntegrable]
  simp [γ]
end SeveralVariables
end

-- Lib.Field.Transcendence.AlgebraicIndependent
section
open Cardinal Set
variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance
variable (R) in
theorem exists_algebraicIndependent_restrict [IsDomain A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin R (range fun i : T ↦ x i)) (x i) := by
  obtain ⟨t, basis⟩ := (AlgebraicIndependent.matroid R A).exists_isBasis (range x) (subset_univ _)
  obtain ⟨independent, subset, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 basis
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  rw [forall_mem_range, image_eq_range] at algebraic
  exact ⟨T, (algebraicIndependent_image injOn).2 independent, algebraic⟩
namespace AlgebraicIndependent
variable [IsDomain A] {x : ι → A}
theorem exists_comp_of_isAlgebraic (hx : AlgebraicIndependent R x) {w : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range w)) (x i)) :
    ∃ f : ι → κ, AlgebraicIndependent R (w ∘ f) := by
  have := (faithfulSMul_iff_algebraMap_injective R A).2 hx.algebraMap_injective
  have := (algebraMap R A).domain_nontrivial
  let M := matroid R A
  obtain ⟨t, ht⟩ := M.exists_isBasis (range w) (subset_univ _)
  have indep : M.Indep (range x) := hx.to_subtype_range
  have spanned : range x ⊆ M.closure (range w) :=
    (range_subset_iff.2 alg).trans matroid_closure_eq.ge
  obtain ⟨e⟩ : Nonempty (range x ↪ t) :=
    indep.cardinalMk_le_isBasis ht.isBasis_closure_right spanned
  let g : ι ↪ t := (Equiv.ofInjective x hx.injective).toEmbedding.trans e
  choose f hf using fun i ↦ ht.subset (g i).2
  exact ⟨f, by simpa [Function.comp_def, hf] using AlgebraicIndependent.comp ht.indep g g.injective⟩
theorem of_isAlgebraic_of_card_le [Finite κ] (hx : AlgebraicIndependent R x) {y : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range y)) (x i)) (card : Nat.card κ ≤ Nat.card ι) :
    AlgebraicIndependent R y := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨f, hf⟩ := hx.exists_comp_of_isAlgebraic alg
  have bijective : f.Bijective := hf.injective.of_comp.bijective_of_nat_card_le card
  exact (algebraicIndependent_equiv (.ofBijective f bijective)).1 hf
open Polynomial in
theorem X_mul_C {n : ℕ} {x : Fin (n + 1) → A} (independent : AlgebraicIndependent R (Fin.tail x))
    (one : x 0 = 1) : AlgebraicIndependent R fun i ↦ X * C (x i) := by
  let B := Algebra.adjoin R (range fun i ↦ X * C (x i))
  have mem (i) : IsAlgebraic B (X * C (x i)) := .of_mem (Algebra.subset_adjoin ⟨i, rfl⟩)
  have first : IsAlgebraic B (X : A[X]) := by simpa [one] using mem 0
  have indeterminate : AlgebraicIndependent A fun _ : Unit ↦ (X : A[X]) := by
    simpa using transcendental_X A
  exact (independent.sumElim_comp indeterminate).of_isAlgebraic_of_card_le
    (Sum.rec (fun _ ↦ first) fun i ↦ .of_mul (by simp) first (mem i.succ)) (by simp [add_comm])
end AlgebraicIndependent
theorem Algebra.exists_algebraicIndependent_of_le_trdeg [IsDomain A] [FaithfulSMul R A] {n : ℕ}
    (le : n ≤ Algebra.trdeg R A) : ∃ x : Fin n → A, AlgebraicIndependent R x := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R A
  obtain ⟨f⟩ : Nonempty (Fin n ↪ s) := by
    simpa [← Cardinal.lift_mk_le', hs.cardinalMk_eq_trdeg] using le
  exact ⟨_, hs.1.comp f f.injective⟩
theorem IntermediateField.trdeg_le_of_forall_not_algebraicIndependent {F K : Type*} [Field F]
    [Field K] [Algebra F K] {k : IntermediateField F K} {n : ℕ}
    (dependent : ∀ f : Fin (n + 1) → K, (∀ i, f i ∈ k) → ¬AlgebraicIndependent F f) :
    Algebra.trdeg F k ≤ n := by
  by_contra! lt
  obtain ⟨f, free⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg (n := n + 1)
    (by simpa using Cardinal.add_one_le_of_lt lt)
  exact dependent _ (fun i ↦ (f i).2) (free.map' (f := k.val) Subtype.val_injective)
variable (R A) in
theorem Algebra.IsAlgebraic.countable [IsDomain R] [IsDomain A] [Module.IsTorsionFree R A]
    [Countable R] [Algebra.IsAlgebraic R A] : Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a
section AlgebraicClosure
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
instance [Countable F] : Countable (algebraicClosure F E) := Algebra.IsAlgebraic.countable F _
instance [IsAlgClosed E] : IsAlgClosed (algebraicClosure F E) := IsAlgClosure.isAlgClosed F
end AlgebraicClosure
theorem Algebra.trdeg_eq_cardinalMk_of_uncountable (R L : Type*) [CommRing R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra R L] [FaithfulSMul R L] :
    trdeg R L = #L := by
  have := (algebraMap R L).domain_nontrivial
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis R L
  simpa [basis.cardinalMk_eq_trdeg, eq_comm] using
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ basis mk_le_aleph0
      aleph0_lt_mk
theorem Algebra.aleph0_le_trdeg_of_uncountable (k L : Type*) [Field k] [Countable k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Uncountable L] : ℵ₀ ≤ trdeg k L :=
  aleph0_lt_mk.le.trans_eq (trdeg_eq_cardinalMk_of_uncountable k L).symm
section Selection
variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}
variable (R x) in
theorem exists_isTranscendenceBasis_restrict [FaithfulSMul R A]
    [Algebra.IsAlgebraic (Algebra.adjoin R (range x)) A] :
    ∃ T : Set ι, IsTranscendenceBasis R fun i : T ↦ x i := by
  obtain ⟨t, subset, basis⟩ := exists_isTranscendenceBasis_subset (R := R) (range x)
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  exact ⟨T, (isTranscendenceBasis_image injOn).2 basis⟩
theorem IsTranscendenceBasis.exists_comp_of_isAlgebraic {z : κ → A} (hz : IsTranscendenceBasis k z)
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A) :
    ∃ T : κ → ι, IsTranscendenceBasis k (x ∘ T) := by
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  obtain ⟨e⟩ : Nonempty (κ ≃ T) := lift_mk_eq'.1 (hz.lift_cardinalMk_eq basis)
  exact ⟨fun i ↦ e i, basis.comp_equiv e⟩
theorem exists_algebraicIndependent_mk_eq_trdeg (R) {A ι : Type} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      Cardinal.mk T = Algebra.trdeg R (Algebra.adjoin R (range x)) := by
  let S := Algebra.adjoin R (range x)
  let r (i) : S := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have generate : ⊤ ≤ Algebra.adjoin R (range r) := Algebra.adjoin_adjoin_coe_preimage.ge.trans
    (Algebra.adjoin_mono fun _ ⟨a, eq⟩ ↦ ⟨a, Subtype.ext eq⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin R (range r)) S := ⟨fun _ ↦ .of_mem (generate trivial)⟩
  have := (algebraMap R A).domain_nontrivial
  have : FaithfulSMul R S := .tower_bot R S A
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict R r
  exact ⟨T, basis.1.map' (f := S.val) Subtype.val_injective, basis.cardinalMk_eq_trdeg⟩
end Selection
theorem AlgHom.trdeg_le_trdeg_adjoin_add {k A L : Type} (W : Type) [Field k] [Field W] [Field L]
    [CommRing A] [Algebra k A] [Algebra k W] [Algebra W L] [Algebra k L] [IsScalarTower k W L]
    {f : A →ₐ[k] L} (injective : Function.Injective f) :
    Algebra.trdeg k A ≤ Algebra.trdeg W (Algebra.adjoin W (range f)) + Algebra.trdeg k W := by
  let T := (Algebra.adjoin W (range f)).restrictScalars k
  rw [add_comm, trdeg_add_eq]
  exact trdeg_le_of_injective (f.codRestrict T fun a ↦ Algebra.subset_adjoin ⟨a, rfl⟩)
    (.of_comp (f := Subtype.val) injective)
variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]
theorem Transcendental.algebraicIndependent_of_aeval_eq {r : W} (hr : Transcendental k r)
    {f : MvPolynomial (Fin 2) k} {z : Fin 2 → L} (eq : f.aeval z = algebraMap W L r) {l : Fin 2}
    (hz : Transcendental W (z l)) : AlgebraicIndependent k z := by
  have independent : AlgebraicIndependent k (Sum.elim ![z l] (algebraMap W L ∘ ![r])) :=
    .sumElim_comp (by simpa) (by simpa)
  have mem : ∀ i, Sum.elim ![z l] (algebraMap W L ∘ ![r]) i ∈ Algebra.adjoin k (range z) := by
    simpa [← eq, Algebra.adjoin_range_eq_range_aeval] using ⟨.X l, by simp⟩
  exact independent.of_isAlgebraic_of_card_le (fun i ↦ .of_mem (mem i)) (by simp)
theorem AlgebraicIndependent.isAlgebraic_of_isAlgebraic_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (algebraic : IsAlgebraic (Algebra.adjoin k (range u)) (algebraMap W L a)) :
    IsAlgebraic k a := by
  by_contra transcendental
  have larger : AlgebraicIndependent k (Sum.elim u fun _ : Unit ↦ algebraMap W L a) :=
    .sumElim_comp (algebraicIndependent_unique_type_iff.2 transcendental) hu
  refine larger.transcendental_adjoin (s := range .inl) (i := .inr ()) (by simp) ?_
  rwa [← range_comp]
open MvPolynomial in
theorem AlgebraicIndependent.mem_range_of_mem_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (mem : algebraMap W L a ∈ IntermediateField.adjoin k (range u)) :
    a ∈ range (algebraMap k W) := by
  obtain ⟨P, Q, ne, eq⟩ := IntermediateField.exists_aeval_ne_zero_eq_div mem
  have same : P.map (algebraMap k W) = C a * Q.map (algebraMap k W) :=
    hu (by simp [aeval_map_algebraMap, eq, ne])
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero (ne_zero_of_map ne)
  use P.coeff d / Q.coeff d
  simpa [coeff_map, div_eq_iff, hd] using congr(($same).coeff d)
end

-- Lib.NumberField.House.Ball
section
open NumberField Module
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace Subring
variable (Λ : Subring (𝓞 F))
def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | house (x : F) ≤ Real.exp z}
theorem mul_mem_logHouseBall {x y : 𝓞 F} {w z : ℝ} (hx : x ∈ Λ.logHouseBall w)
    (hy : y ∈ Λ.logHouseBall z) :
    x * y ∈ Λ.logHouseBall (w + z) :=
  ⟨mul_mem hx.1 hy.1, (house_mul_le (x : F) y).trans <|
    (mul_le_mul hx.2 hy.2 (house_nonneg _) (Real.exp_nonneg w)).trans_eq (Real.exp_add w z).symm⟩
theorem zero_mem_logHouseBall {z : ℝ} : 0 ∈ Λ.logHouseBall z :=
  ⟨zero_mem _, by simp [house, Real.exp_nonneg]⟩
theorem one_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 1 ∈ Λ.logHouseBall z :=
  ⟨one_mem _, by simpa [house]⟩
theorem logHouseBall_mono {w z : ℝ} (hwz : w ≤ z) : Λ.logHouseBall w ⊆ Λ.logHouseBall z :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (Real.exp_le_exp.2 hwz)⟩
variable {Λ} {a b : 𝓞 F} {y z : ℝ}
theorem add_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) (hb : b ∈ Λ.logHouseBall z) :
    a + b ∈ Λ.logHouseBall (z + 1) := by
  refine ⟨add_mem ha.1 hb.1, (house_add_le (a : F) b).trans ?_⟩
  grw [ha.2, hb.2, ← mul_two, Real.exp_one_gt_two, Real.exp_add]
theorem neg_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) : -a ∈ Λ.logHouseBall z :=
  ⟨neg_mem ha.1, by simpa [house] using ha.2⟩
theorem intCast_mem_logHouseBall_of_le_exp {c : ℤ} (le : |(c : ℝ)| ≤ Real.exp z) :
    ↑c ∈ Λ.logHouseBall z :=
  ⟨intCast_mem _ c, by simpa⟩
theorem natCast_mem_logHouseBall {k : ℕ} (le : k ≤ Real.exp z) : ↑k ∈ Λ.logHouseBall z :=
  mod_cast intCast_mem_logHouseBall_of_le_exp (c := k) (by simpa)
theorem choose_mem_logHouseBall (m k : ℕ) : ↑(m.choose k) ∈ Λ.logHouseBall m := by
  refine natCast_mem_logHouseBall ?_
  grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
  exact mod_cast m.choose_le_two_pow k
theorem sum_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F}
    (mem : ∀ x, f x ∈ Λ.logHouseBall z) (le : Fintype.card σ ≤ Real.exp y) :
    ∑ x, f x ∈ Λ.logHouseBall (z + y) := by
  refine ⟨sum_mem fun x _ => (mem x).1, ?_⟩
  push_cast
  grw [house_sum_le_sum_house, (mem _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le,
    Real.exp_add, mul_comm]
theorem prod_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F} {z : σ → ℝ}
    (mem : ∀ x, f x ∈ Λ.logHouseBall (z x)) : ∏ x, f x ∈ Λ.logHouseBall (∑ x, z x) := by
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact Λ.one_mem_logHouseBall le_rfl
  | cons x I _ ih => simpa using Λ.mul_mem_logHouseBall (mem x) ih
theorem pow_mem_logHouseBall (ha : a ∈ Λ.logHouseBall y) (j : ℕ) :
    a ^ j ∈ Λ.logHouseBall (j * y) := by
  simpa using prod_mem_logHouseBall fun _ : Fin j ↦ ha
theorem exists_intCast_eq (ha : a ∈ logHouseBall ⊥ z) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Real.exp z ∧ k = a := by
  obtain ⟨⟨k, rfl⟩, le⟩ := ha
  exact ⟨k, by simpa using le, rfl⟩
end Subring
end
end
