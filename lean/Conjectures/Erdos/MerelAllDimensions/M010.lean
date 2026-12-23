import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M006
import Conjectures.Erdos.MerelAllDimensions.M007
import Conjectures.Erdos.MerelAllDimensions.M008

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Field.Automorphism.Steinitz
section
open Cardinal Set
open Polynomial (aeval)
variable {L : Type*} [Field L] [IsAlgClosed L]
variable {R : Type*} [CommRing R]
theorem AlgHom.exists_algEquiv_range_of_ker_eq {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B] {ι : R →ₐ[k] A} {ι' : R →ₐ[k] B}
    (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ e : ι.range ≃ₐ[k] ι'.range, ∀ x, e (ι.rangeRestrict x) = ι'.rangeRestrict x :=
  let e := Ideal.quotientKerEquivRange ι
  let e' := (Ideal.quotientEquivAlgOfEq k ker_eq).trans (Ideal.quotientKerEquivRange ι')
  ⟨e.symm.trans e', fun x ↦ congrArg e' (e.symm_apply_apply x)⟩
namespace IsAlgClosed
theorem exists_algEquiv_apply_eq_of_trdeg_eq {k : Type*} [CommRing k] [Algebra k R] [Algebra k L]
    {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι')
    (trdeg_eq : Algebra.trdeg ι.range L = Algebra.trdeg ι'.range L) :
    ∃ σ : L ≃ₐ[k] L, ∀ x, σ (ι x) = ι' x := by
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ι.range L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis ι'.range L
  obtain ⟨b⟩ : Nonempty (B ≃ B') := by
    rw [← Cardinal.eq, hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, trdeg_eq]
  replace hB' := hB'.comp_equiv b
  have := isAlgClosure_of_transcendence_basis _ hB
  have := isAlgClosure_of_transcendence_basis _ hB'
  let ρ := hB.1.aevalEquiv.symm.toRingEquiv.trans <|
    (MvPolynomial.mapEquiv B e.toRingEquiv).trans hB'.1.aevalEquiv.toRingEquiv
  let σ := IsAlgClosure.equivOfEquiv L L ρ
  have value (x) : σ (ι x) = ι' x := by
    simpa [ρ, he] using! IsAlgClosure.equivOfEquiv_algebraMap L L ρ
      (algebraMap ι.range _ (ι.rangeRestrict x))
  exact ⟨.ofRingEquiv (f := σ) fun c ↦ by simpa using value (algebraMap k R c), value⟩
theorem exists_algEquiv_apply_eq_of_ker_eq {k : Type*} [Field k] [Algebra k R] [Algebra k L]
    (finite : Algebra.trdeg k R < ℵ₀) {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ σ : Gal(L/k), ∀ x, σ (ι x) = ι' x := by
  obtain ⟨e, -⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  have small : Algebra.trdeg k ι.range < ℵ₀ := lift_lt_aleph0.1 <|
    (lift_trdeg_le_of_surjective _ ι.rangeRestrict_surjective).trans_lt (lift_lt_aleph0.2 finite)
  refine exists_algEquiv_apply_eq_of_trdeg_eq ker_eq (Cardinal.eq_of_add_eq_add_left ?_ small)
  rw [trdeg_add_eq, e.trdeg_eq, trdeg_add_eq]
end IsAlgClosed
variable {F : Type*} [Field F] [Algebra F L] {a b : L}
theorem IntermediateField.exists_algEquiv_extend_of_isAlgebraic {E : IntermediateField F L}
    [Algebra.IsAlgebraic F E] (ι : E →ₐ[F] L) : ∃ τ : Gal(L/F), ∀ a : E, τ a = ι a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := E.val) (trdeg_eq_zero.trans_lt aleph0_pos)
    (Ideal.ext (by simp))
theorem IsConjRoot.exists_algEquiv_apply_eq (conj : IsConjRoot F a b) :
    ∃ σ : Gal(L/F), σ a = b := by
  have ker_eq : RingHom.ker (aeval (R := F) a) = RingHom.ker (aeval (R := F) b) := by
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly.ker_aeval_eq_span_minpoly, conj]
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType ker_eq
  exact ⟨σ, by simpa using hσ .X⟩
theorem Transcendental.exists_algEquiv_apply_eq (ha : Transcendental F a)
    (hb : Transcendental F b) : ∃ σ : L ≃ₐ[F] L, σ a = b :=
  IsConjRoot.exists_algEquiv_apply_eq <| by
    rw [IsConjRoot, minpoly.eq_zero (ha ·.isAlgebraic), minpoly.eq_zero (hb ·.isAlgebraic)]
theorem Transcendental.exists_algEquiv_apply_eq_add (ha : Transcendental F a)
    (hb : IsAlgebraic F b) : ∃ σ : L ≃ₐ[F] L, σ a = a + b :=
  ha.exists_algEquiv_apply_eq fun sum ↦ ha (by simpa using sum.sub hb)
theorem IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv [CharZero L]
    (fixed : ∀ φ : L ≃ₐ[F] L, φ a = a) : a ∈ range (algebraMap F L) := by
  have : CharZero F := (algebraMap F L).charZero
  have ha : IsAlgebraic F a := by
    by_contra transcendental
    obtain ⟨σ, moves⟩ : ∃ σ : Gal(L/F), σ a = a + 1 :=
      Transcendental.exists_algEquiv_apply_eq_add transcendental isAlgebraic_one
    simp [fixed] at moves
  by_contra notMem
  obtain ⟨b, ne, conj⟩ : ∃ b, a ≠ b ∧ IsConjRoot F a b :=
    (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible ha.isIntegral).separable
      (IsAlgClosed.splits _)).1 notMem
  obtain ⟨σ, rfl⟩ := conj.exists_algEquiv_apply_eq
  exact ne (fixed σ).symm
instance [CharZero L] : Algebra.IsInvariant F L Gal(L/F) :=
  ⟨fun _ ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv⟩
end

-- Lib.Field.Embedding
alias Up0326_funext := funext
section
open Cardinal IntermediateField MvPolynomial Set
universe u
theorem eventually_map_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {a : R} (ne : a ≠ 0) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [CommRing κ] [CharP κ p] (ψ : R →+* κ), ψ a ≠ 0 := by
  obtain ⟨n, n_ne, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [Filter.eventually_gt_atTop n.natAbs] with p lt κ _ _ ψ zero
  have p_dvd : (p : ℤ) ∣ n := by simpa [zero, CharP.intCast_eq_zero_iff κ p] using map_dvd ψ dvd
  exact n_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs p_dvd lt)
theorem IsAlgClosed.exists_comp_eq_of_injective {A L : Type*} (R : Type*) [CommRing A]
    [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Algebra.IsAlgebraic A R] [Field L]
    [IsAlgClosed L] {f : A →+* L} (injective : Function.Injective f) :
    ∃ ι : R →+* L, ι.comp (algebraMap A R) = f := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A L).2 injective
  have := injective.isDomain
  exact ⟨_, (lift : R →ₐ[A] L).comp_algebraMap⟩
theorem IsAlgClosed.exists_ringHom_extend_of_isIntegral {A B E : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [Field E] [IsAlgClosed E] (f : A →+* E)
    (ker_le : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* E, g.comp (algebraMap A B) = f := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, prime, under_eq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) ⊥ ker_le
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective (B ⧸ Q)
    (RingHom.lift_injective_of_ker_le_ideal (Q.under A) under_eq.le under_eq.ge)
  exact ⟨g.comp (Ideal.Quotient.mk Q), RingHom.ext fun a ↦ congr($hg (Ideal.Quotient.mk _ a))⟩
theorem IsTranscendenceBasis.exists_algHom_comp_eq {k K Ω ι : Type*} [Field k] [CommRing K]
    [IsDomain K] [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k Ω] {z : ι → K}
    (hz : IsTranscendenceBasis k z) {x : ι → Ω} (hx : AlgebraicIndependent k x) :
    ∃ j : K →ₐ[k] Ω, j ∘ z = x := by
  have := hz.isAlgebraic
  let e := hz.1.aevalEquiv
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_comp_eq_of_injective K
    (f := ((aeval x).comp e.symm.toAlgHom).toRingHom)
    (Function.Injective.comp (g := aeval x) hx e.symm.injective)
  have value (p : MvPolynomial ι k) : j (aeval z p) = aeval x p := by
    simpa [e] using congr($hj (e p))
  exact ⟨⟨j, fun c ↦ by simpa using value (C c)⟩, Up0326_funext fun i ↦ by simpa using value (X i)⟩
theorem nonempty_algHom_of_trdeg_le {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [IsAlgClosed L] (le : Algebra.trdeg K M ≤ Algebra.trdeg K L) :
    Nonempty (M →ₐ[K] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K M
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  obtain ⟨e⟩ : #s ≤ #t := by rwa [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
  exact (hs.exists_algHom_comp_eq (ht.1.comp e e.injective)).nonempty
abbrev UniversalDomain (K : Type u) [Field K] : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial ℕ K))
end

-- Lib.Field.Automorphism.Complex
section
open Cardinal IntermediateField Set
theorem Subfield.countable_closure {L : Type*} [Field L] {s : Set L} (hs : s.Countable) :
    Countable (closure s) :=
  mk_le_aleph0_iff.1 ((cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl))
theorem Algebra.EssFiniteType.countable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Countable k] [EssFiniteType k L] : Countable L := by
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  have countable : Countable (IntermediateField.adjoin k (s : Set L)) :=
    Subfield.countable_closure ((countable_range _).union s.countable_toSet)
  rwa [top, topEquiv.countable_iff] at countable
instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K
namespace AlgebraicNumbers
noncomputable scoped instance : Algebra (AlgebraicClosure ℚ) ℂ :=
  (IsAlgClosed.lift (R := ℚ)).toAlgebra
end AlgebraicNumbers
section
namespace Complex
end Complex
open Complex
instance Complex.uncountable : Uncountable ℂ := ofReal_injective.uncountable
variable {k : Type*} [Field k] [Algebra k ℂ] {z : ℂ}
instance (priority := low) : CharZero k := (algebraMap k ℂ).charZero
instance [Countable k] : Fact (ℵ₀ ≤ Algebra.trdeg k ℂ) :=
  ⟨Algebra.aleph0_le_trdeg_of_uncountable k ℂ⟩
instance : IsAlgClosed (algebraicClosure k ℂ).toSubfield :=
  IsAlgClosure.isAlgClosed k (K := algebraicClosure k ℂ)
instance [Countable k] : Countable (algebraicClosure k ℂ).toSubfield :=
  Algebra.IsAlgebraic.countable k (algebraicClosure k ℂ)
instance {κ : Type} [Fintype κ] [Countable k] (t : κ → ℂ) :
    Countable (adjoin k (range t)).toSubfield :=
  Algebra.EssFiniteType.countable k (adjoin k (range t))
theorem Complex.exists_ringHom_injective_of_mk_le_continuum {A : Type} [CommRing A] [IsDomain A]
    [CharZero A] (card_le : #A ≤ 𝔠) : ∃ j : A →+* ℂ, Function.Injective j := by
  obtain ⟨j⟩ : Nonempty (FractionRing A →ₐ[ℚ] ℂ) := nonempty_algHom_of_trdeg_le <| by
    rw [Algebra.trdeg_eq_cardinalMk_of_uncountable ℚ ℂ]
    exact ciSup_le' fun s ↦ (mk_set_le s.1).trans (by simpa [mk_complex])
  exact ⟨j.toRingHom.comp (algebraMap _ _), j.injective.comp (IsFractionRing.injective A _)⟩
theorem Complex.nonempty_ringHom_of_countable (K : Type) [Field K] [Countable K] [CharZero K] :
    Nonempty (K →+* ℂ) :=
  (exists_ringHom_injective_of_mk_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)).nonempty
theorem Complex.exists_ringEquiv_apply_eq_of_injective {A : Type*} [CommRing A] [Countable A]
    {ι ι' : A →+* ℂ} (hι : Function.Injective ι) (hι' : Function.Injective ι') :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x := by
  have ker_eq : RingHom.ker ι = RingHom.ker ι' := by simp_all [RingHom.injective_iff_ker_eq_bot]
  have (f : A →ₐ[ℤ] ℂ) : Countable f.range := (countable_range f).to_subtype
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq
    (ι := ι.toIntAlgHom) (ι' := ι'.toIntAlgHom) ker_eq
    (by simp only [Algebra.trdeg_eq_cardinalMk_of_uncountable])
  exact ⟨σ, hσ⟩
theorem Complex.exists_ringEquiv_apply_eq {K : Type*} [Field K] [Countable K] (ι ι' : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x :=
  exists_ringEquiv_apply_eq_of_injective ι.injective ι'.injective
theorem Complex.surjective_comp {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ) :
    Function.Surjective fun σ : ℂ ≃+* ℂ ↦ σ.toRingHom.comp ι :=
  fun ι' ↦ (exists_ringEquiv_apply_eq ι ι').imp fun _ eq ↦ RingHom.ext eq
theorem Complex.isAlgebraic_of_countable_conjugates {C : Set ℂ} (countable : C.Countable)
    (conjugates : ∀ σ : Gal(ℂ/k), σ z ∈ C) : IsAlgebraic k z := by
  by_contra hz
  have translate : ((z + ·) ⁻¹' C).Countable := countable.preimage (add_right_injective z)
  refine not_countable_complex ((countable.union translate).mono fun w _ ↦ ?_)
  by_cases hw : IsAlgebraic k w
  · obtain ⟨σ, moves : σ z = z + w⟩ := Transcendental.exists_algEquiv_apply_eq_add hz hw
    simp [← moves, conjugates]
  · obtain ⟨σ, rfl : σ z = w⟩ := Transcendental.exists_algEquiv_apply_eq hz hw
    simp [conjugates]
theorem Complex.mem_range_of_forall_ringEquiv_eq {K : Type*} [Field K] (ι : K →+* ℂ)
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) : z ∈ ι.range :=
  let := ι.toAlgebra
  IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := K) fun σ ↦ hz σ σ.commutes
theorem IntermediateField.mem_of_forall_ringEquiv_eq {K : IntermediateField k ℂ}
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ z = z) : z ∈ K := by
  simpa using mem_range_of_forall_ringEquiv_eq (algebraMap K ℂ) fun σ fixes ↦
    hz σ (Subtype.forall.1 fixes)
instance : Algebra.IsInvariant ℚ ℂ (ℂ ≃+* ℂ) :=
  ⟨fun _ fixed ↦ mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ ↦ fixed σ⟩
variable (k) in
theorem Complex.index_range_toRingAut :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.index = Module.finrank ℚ k := by
  let e := (algebraMap k ℂ).toRatAlgHom
  rw [e.equivFieldRange.toLinearEquiv.finrank_eq,
    e.fieldRange.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)]
  refine congrArg _ (le_antisymm ?_ fun σ fixes ↦ ⟨.ofRingEquiv fun a ↦ fixes ⟨_, a, rfl⟩, rfl⟩)
  rintro _ ⟨g, rfl⟩ ⟨_, a, rfl⟩
  exact g.commutes a
end
end

-- Lib.Field.Transcendence.Dimension
section
open Cardinal IntermediateField MvPolynomial Set
variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]
section Hull
variable {s : Set L} {y : σ → L}
namespace IntermediateField
variable (K) in
noncomputable def algebraicHull (s : Set L) : IntermediateField K L :=
  (algebraicClosure (adjoin K s) L).restrictScalars K
instance : IsIntegrallyClosedIn (algebraicHull K s) L :=
  inferInstanceAs (IsIntegrallyClosedIn (algebraicClosure (adjoin K s) L) L)
theorem mem_algebraicHull {z : L} : z ∈ algebraicHull K s ↔ IsAlgebraic (adjoin K s) z :=
  mem_algebraicClosure_iff
theorem subset_algebraicHull : s ⊆ algebraicHull K s :=
  fun _ mem ↦ mem_algebraicHull.2 (isAlgebraic_adjoin_of_mem K mem)
end IntermediateField
theorem AlgebraicIndependent.isTranscendenceBasis_algebraicHull (hy : AlgebraicIndependent K y) :
    IsTranscendenceBasis K fun i =>
      (⟨y i, subset_algebraicHull (mem_range_self i)⟩ : algebraicHull K (range y)) :=
  isTranscendenceBasis_of_isAlgebraic hy fun _ => mem_algebraicHull.mp
end Hull
theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  ·
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      fun P Q lt => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) lt
  ·
    refine iSup_le fun chain => ?_
    obtain ⟨P, _, _⟩ := Ideal.nonempty_primesOver (S := S) chain.head.asIdeal
    obtain ⟨lift, length_eq, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain P
    exact length_eq ▸ Order.LTSeries.length_le_krullDim lift
theorem ringKrullDim_eq_of_trdeg_eq {B : Type*} [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] {n : ℕ} (trdeg_eq : Algebra.trdeg K B = n) : ringKrullDim B = n := by
  obtain ⟨s, φ, injective, integral⟩ := exists_integral_inj_algHom_of_fg K B
  algebraize [φ.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr injective
  obtain rfl : s = n := by
    simpa [trdeg_eq_zero, trdeg_eq] using lift_trdeg_add_eq K (MvPolynomial (Fin s) K) B
  rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) K) B]
  simp
section Basis
variable {k ι : Type*} [Field k] [Algebra k K] {u : ι → K}
theorem FunctionField.exists_isTranscendenceBasis_of_trdeg_eq {n : ℕ} (hn : Algebra.trdeg k K = n) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z :=
  (Algebra.exists_algebraicIndependent_of_le_trdeg hn.ge).imp fun _ hz ↦
    hz.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hn])
theorem IsTranscendenceBasis.exists_forall_mem (hu : IsTranscendenceBasis k u) (X : Set K)
    [Algebra.IsAlgebraic (adjoin k X) K] :
    ∃ z : ι → K, IsTranscendenceBasis k z ∧ ∀ i, z i ∈ X :=
  have ⟨T, basis⟩ := hu.exists_comp_of_isAlgebraic (x := ((↑) : X → K))
    (by rwa [Subtype.range_coe, ← isAlgebraic_adjoin_iff_top])
  ⟨_, basis, fun i ↦ (T i).2⟩
theorem IsTranscendenceBasis.exists_adjoin_range_eq_top [CharZero k]
    (hu : IsTranscendenceBasis k u) (fg : Algebra.EssFiniteType k K) {W : Submodule k K}
    (top : adjoin k (W : Set K) = ⊤) :
    ∃ w : Option ι → K, range w ⊆ W ∧ adjoin k (range w) = ⊤ ∧
      IsTranscendenceBasis k (w ∘ some) := by
  have : Algebra.IsAlgebraic (adjoin k (W : Set K)) K := ⟨fun _ ↦ .of_mem (top.ge trivial)⟩
  obtain ⟨z, hz, mem⟩ := hu.exists_forall_mem W
  let Ω := adjoin k (range z)
  have := hz.finiteDimensional_adjoin
  let g (φ : K →ₐ[Ω] AlgebraicClosure Ω) := (φ.restrictScalars k).toLinearMap.domRestrict W
  have differ : g.Injective := fun _ _ eq ↦ AlgHom.restrictScalars_injective k
    (algHom_ext_of_adjoin_eq_top top fun a ha ↦ congr($eq ⟨a, ha⟩))
  obtain ⟨θ, separates⟩ : ∃ θ : W, (g · θ).Injective := by
    simpa only [injOn_univ] using finite_univ.exists_injOn_apply differ.injOn
  have primitive : Ω⟮θ.1⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval' Ω _
    (fun _ ↦ IsAlgClosed.splits _) _).2 separates
  refine ⟨(·.elim θ z), by simpa [range_subset_iff, Option.forall] using mem, ?_, hz⟩
  rw [Option.range_elim, ← union_singleton, ← adjoin_adjoin_left, primitive,
    IntermediateField.restrictScalars_top]
end Basis
variable (K) in
noncomputable def pointDim (x : σ → L) : ℕ :=
  (Algebra.trdeg K (adjoin K (range x))).toNat
theorem trdeg_adjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (adjoin K (range x)) = pointDim K x :=
  (cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K _)).symm
open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_algebraAdjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (Algebra.adjoin K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isFractionRing K _ (adjoin K (range x))).trans (trdeg_adjoin_eq_pointDim x)
theorem trdeg_algebraicHull_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (algebraicHull K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isAlgebraic K _ (algebraicClosure (adjoin K (range x)) L)).trans
    (trdeg_adjoin_eq_pointDim x)
theorem AlgebraicIndependent.pointDim_eq_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) : pointDim K x = Fintype.card σ := by
  simpa [trdeg_algebraicHull_eq_pointDim] using
    hx.isTranscendenceBasis_algebraicHull.lift_cardinalMk_eq_trdeg.symm
theorem AlgebraicIndependent.trdeg_adjoin_add_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg (adjoin K (range x)) L + Fintype.card σ = Algebra.trdeg K L := by
  rw [add_comm, ← hx.pointDim_eq_card, ← trdeg_adjoin_eq_pointDim, trdeg_add_eq]
theorem pointDim_le_of_isAlgebraic [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (algebraic : ∀ t, IsAlgebraic (adjoin K (range x)) (y t)) : pointDim K y ≤ pointDim K x := by
  have le : adjoin K (range y) ≤ algebraicHull K (range x) :=
    adjoin_le_iff.2 (range_subset_iff.2 fun t ↦ mem_algebraicHull.2 (algebraic t))
  simpa [trdeg_adjoin_eq_pointDim, trdeg_algebraicHull_eq_pointDim] using
    trdeg_le_of_injective _ (inclusion_injective le)
theorem pointDim_le_of_mem_adjoin [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (mem : ∀ t, y t ∈ adjoin K (range x)) : pointDim K y ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun t ↦ .of_mem (mem t)
theorem pointDim_mono [Finite σ] [Finite τ] {c : σ → L} {x : τ → L} (h : range c ⊆ range x) :
    pointDim K c ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun i ↦ isAlgebraic_adjoin_of_mem K (h (mem_range_self i))
theorem AlgebraicIndependent.card_le_pointDim [Finite σ] [Fintype τ] {x : σ → L} {e : τ → σ}
    (free : AlgebraicIndependent K (x ∘ e)) : Fintype.card τ ≤ pointDim K x :=
  free.pointDim_eq_card.ge.trans (pointDim_mono (range_comp_subset_range ..))
theorem exists_finset_algebraicIndependent_card_eq_pointDim [Finite σ] (x : σ → L) :
    ∃ T : Finset σ, T.card = pointDim K x ∧ AlgebraicIndependent K (fun t : T ↦ x t) ∧
      ∀ s, IsAlgebraic (adjoin K (range fun t : T ↦ x t)) (x s) := by
  obtain ⟨T, independent, algebraic⟩ := exists_algebraicIndependent_restrict K x
  lift T to Finset σ using T.toFinite
  simp only [← isAlgebraic_adjoin_iff] at algebraic
  have same : pointDim K (fun t : T ↦ x t) = pointDim K x :=
    (pointDim_mono (range_comp_subset_range _ x)).antisymm (pointDim_le_of_isAlgebraic algebraic)
  exact ⟨T, by simpa using independent.pointDim_eq_card.symm.trans same, independent, algebraic⟩
theorem Algebra.EssFiniteType.exists_algebraicIndependent_subset
    (fg : EssFiniteType K L) (S : Set L) :
    ∃ (p : ℕ) (τ : Fin p → L), AlgebraicIndependent K τ ∧ range τ ⊆ S ∧
      ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin K (range τ)) a := by
  obtain ⟨T, free, algebraic⟩ := exists_algebraicIndependent_restrict K ((↑) : S → L)
  have : Finite T := finite_of_algebraicIndependent free
  let e := (Finite.equivFin T).symm
  refine ⟨_, _, free.comp e e.injective, by simp [range_subset_iff], fun a ha ↦ ?_⟩
  rw [e.surjective.range_comp, IntermediateField.isAlgebraic_adjoin_iff]
  exact algebraic ⟨a, ha⟩
theorem pointDim_le_fintypeCard [Fintype σ] (x : σ → L) : pointDim K x ≤ Fintype.card σ := by
  obtain ⟨T, card_eq, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  exact card_eq ▸ T.card_le_univ
theorem pointDim_le_iff_forall_not_algebraicIndependent [Finite σ] {x : σ → L} {a : ℕ} :
    pointDim K x ≤ a ↔ ∀ j : Fin (a + 1) → σ, ¬ AlgebraicIndependent K (x ∘ j) := by
  refine ⟨fun dim_le j independent => ?_, fun dependent => ?_⟩
  · simpa using independent.card_le_pointDim.trans dim_le
  · by_contra! lt_dim
    obtain ⟨T, card_eq, independent, -⟩ :=
      exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
    obtain ⟨j⟩ : Nonempty (Fin (a + 1) ↪ T) :=
      Function.Embedding.nonempty_of_card_le (by simpa [card_eq] using lt_dim)
    exact dependent (fun i => j i) (independent.comp j j.injective)
theorem pointDim_sum_elim [Finite σ] [Finite τ] (c : σ → L) (x : τ → L) :
    pointDim K (Sum.elim c x) = pointDim K c + pointDim (adjoin K (range c)) x := by
  rw [pointDim, pointDim, pointDim, ← toNat_add (trdeg_lt_aleph0 ..) (trdeg_lt_aleph0 ..),
    trdeg_add_eq, Sum.elim_range, ← adjoin_adjoin_left]
  rfl
end

-- Lib.Field.PointSpecialization
section
open Cardinal IntermediateField MvPolynomial Set
theorem AlgebraicIndependent.specializesOver {R A B σ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {x : σ → A} (hx : AlgebraicIndependent R x)
    (y : σ → B) : SpecializesOver R x y := fun q hq => by
  rw [hx.eq_zero_of_aeval_eq_zero q hq, map_zero]
variable {K L M σ : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] {x : σ → L}
  {y : σ → M}
theorem SpecializesOver.exists_algHom_comp_eq (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) (top : adjoin K (range x) = ⊤) : ∃ f : L →ₐ[K] M, f ∘ x = y := by
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq (le_antisymm hxy hyx)
  have : IsFractionRing (MvPolynomial.aeval (R := K) x).range L :=
    Subalgebra.isFractionRing_of_adjoin_eq_top top (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X x i⟩)
  have injective : Function.Injective ((Subalgebra.val _).comp e.toAlgHom) :=
    Subtype.val_injective.comp e.injective
  refine ⟨IsFractionRing.liftAlgHom injective, funext fun i ↦ ?_⟩
  simpa [he] using IsFractionRing.lift_algebraMap (K := L) injective (AlgHom.rangeRestrict _ (X i))
theorem SpecializesOver.aeval_div {R τ : Type*} [CommRing R] [Algebra R L] [Algebra R M]
    (hxy : SpecializesOver R x y) (a b : τ → MvPolynomial σ R) (hb : ∀ t, (b t).aeval y ≠ 0) :
    SpecializesOver R (fun t ↦ (a t).aeval x / (b t).aeval x)
      fun t ↦ (a t).aeval y / (b t).aeval y := by
  let N : Submonoid (MvPolynomial σ R) := (IsUnit.submonoid M).comap (MvPolynomial.aeval y)
  have unit_y (B : N) : IsUnit (B.1.aeval y) := B.2
  have unit_x (B : N) : IsUnit (B.1.aeval x) := .mk0 _ (mt (hxy B) (unit_y B).ne_zero)
  let f : Localization N →ₐ[R] L := IsLocalization.liftAlgHom unit_x
  let g : Localization N →ₐ[R] M := IsLocalization.liftAlgHom unit_y
  have ker_le (w) : f w = 0 → g w = 0 := by
    obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective N w
    simpa [f, g, IsLocalization.lift_mk'] using hxy A
  let z (t) := IsLocalization.mk' (M := N) (Localization N) (a t) ⟨b t, (hb t).isUnit⟩
  intro q
  simpa [comp_aeval_apply, f, g, z, IsLocalization.lift_mk', div_eq_mul_inv] using!
    ker_le (q.aeval z)
theorem IsIntegrallyClosedIn.of_forall_specializesOver_conjugate (C : Type*) [CharZero K] [Field C]
    [Algebra K C] [Algebra C M] [IsScalarTower K C M] [IsIntegrallyClosedIn C M] (i : L →ₐ[K] M)
    (top : adjoin K (range x) = ⊤)
    (h : ∀ g : M →ₐ[K] AlgebraicClosure M, SpecializesOver C (i ∘ x) (g ∘ i ∘ x)) :
    IsIntegrallyClosedIn K L := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K L).injective, fun {a} ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := algebraMap_eq_of_integral (R := C) (ha.map i).tower_top
  obtain ⟨p, q, ne, eq⟩ := exists_aeval_ne_zero_eq_div (top.ge (mem_top (x := a)))
  let j := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  have fixed (g : M →ₐ[K] AlgebraicClosure M) : g (i a) = j (algebraMap C M c) := by
    have conjugate : SpecializesOver C (fun _ : Unit ↦ i a) fun _ ↦ g (i a) := by
      simpa [eq, ne, aeval_map_algebraMap, Function.comp_def, ← comp_aeval_apply] using
        (h g).aeval_div (fun _ ↦ p.map (algebraMap K C)) fun _ : Unit ↦ q.map (algebraMap K C)
    exact conjugate.apply_eq_algebraMap (i := ()) hc.symm
  rw [hc] at fixed
  have := Algebra.charZero_of_charZero K M
  obtain ⟨b, eq : j (algebraMap K M b) = j (i a)⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun g ↦ fixed (g.toAlgHom.comp j)
  exact ⟨b, i.injective ((i.commutes b).trans (j.injective eq))⟩
section LinearDisjoint
variable {F τ : Type*} [Field F] [Algebra K F] [Algebra F L] [Algebra F M] [IsScalarTower K F L]
  [IsScalarTower K F M]
open Algebra TensorProduct in
theorem SpecializesOver.sumElim_of_linearDisjoint {u : τ → L} {v : τ → M}
    (huv : SpecializesOver F u v) (hxy : SpecializesOver K x y) (A : Subalgebra F L)
    {B : Subalgebra K L} (disjoint : B.LinearDisjoint (A.restrictScalars K)) (hu : range u ⊆ A)
    (hx : range x ⊆ B) : SpecializesOver F (Sum.elim u x) (Sum.elim v y) := by
  let U := Algebra.adjoin F (range u)
  let X := Algebra.adjoin K (range x)
  have rings : (U.restrictScalars K).LinearDisjoint X :=
    disjoint.symm.of_le_of_flat_left (adjoin_le hu :) (adjoin_le hx)
  obtain ⟨φ : U →ₐ[F] M, hφ⟩ := huv.exists_algHom
  obtain ⟨ψ : X →ₐ[K] M, hψ⟩ := hxy.exists_algHom
  let f := productLeftAlgHom U.val X.val
  let g := productLeftAlgHom φ ψ
  let z : τ ⊕ σ → U ⊗[K] X :=
    Sum.elim (⟨u ·, subset_adjoin ⟨_, rfl⟩⟩ ⊗ₜ 1) (1 ⊗ₜ ⟨x ·, subset_adjoin ⟨_, rfl⟩⟩)
  have images : SpecializesOver F (f ∘ z) (g ∘ z) := comp_of_injective z f rings.injective g
  convert images <;> ext (_ | _) <;> simp [f, g, z, hφ, hψ]
theorem SpecializesOver.extendScalars_of_linearDisjoint (hxy : SpecializesOver K x y)
    (disjoint : (adjoin K (range x)).LinearDisjoint F) : SpecializesOver F x y :=
  have empty : SpecializesOver F ![] ![] := algebraicIndependent_empty_type.specializesOver _
  (empty.sumElim_of_linearDisjoint hxy ⊥ disjoint (by simp) (subset_adjoin ..)).comp .inr
end LinearDisjoint
theorem SpecializesOver.pointDim_le [Finite σ] (hxy : SpecializesOver K x y) :
    pointDim K y ≤ pointDim K x := by
  obtain ⟨T, card_eq, free, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  simpa [card_eq] using ((hxy.comp _).algebraicIndependent free).card_le_pointDim
theorem SpecializesOver.exists_algHom_adjoin (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) :
    ∃ φ : adjoin K (range x) →ₐ[K] M, ∀ i, φ ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = y i := by
  let x' (i) : adjoin K (range x) := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have forth : SpecializesOver K x' x := algHom_comp x' (val _)
  have back : SpecializesOver K x x' := of_injective x' (val _) Subtype.val_injective
  obtain ⟨φ, hφ⟩ := (forth.trans hxy).exists_algHom_comp_eq (hyx.trans back)
    (adjoin_range_coord_eq_top K x)
  exact ⟨φ, congrFun hφ⟩
theorem SpecializesOver.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hxy : SpecializesOver K x y) (hyx : SpecializesOver K y x) : ∃ τ : Gal(L/K), τ ∘ x = y := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType
    (le_antisymm hxy hyx)
  exact ⟨τ, funext fun i ↦ by simpa using hτ (X i)⟩
theorem AlgebraicIndependent.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) : ∃ τ : Gal(L/K), τ ∘ x = y :=
  (hx.specializesOver y).exists_algEquiv_comp_eq (hy.specializesOver x)
theorem SpecializesOver.symm_of_pointDim_le [Finite σ] (hxy : SpecializesOver K x y)
    (hdim : pointDim K x ≤ pointDim K y) : SpecializesOver K y x := by
  obtain ⟨φ, hφ⟩ := hxy.exists_algHom
  obtain ⟨T, card_eq, independent, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  have injective : Function.Injective φ := φ.injective_of_algebraicIndependent independent
    (fun i ↦ ⟨_, hφ i⟩) (by simpa [trdeg_algebraAdjoin_eq_pointDim, card_eq])
  let x' (i : σ) : Algebra.adjoin K (range x) := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain rfl : φ ∘ x' = y := funext hφ
  exact comp_of_injective x' φ injective (Subalgebra.val _)
variable (L) in
theorem vanishingIdeal_setOf_specializesOver {R : Type*} [IsAlgClosed L] [CommRing R] [IsDomain R]
    [Algebra K R] [Finite σ] (x : σ → R) :
    vanishingIdeal K {a : σ → L | SpecializesOver K x a} = RingHom.ker (aeval x) :=
  have := RingHom.ker_isPrime (aeval (R := K) x)
  IsPrime.vanishingIdeal_zeroLocus (RingHom.ker (aeval x))
end

-- Lib.Field.Transcendence.Derivation
section
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
section
namespace Derivation
end Derivation
open Derivation
theorem Algebra.FormallySmooth.of_charZero (A L : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [Field L] [Algebra A L] [FaithfulSMul A L] : Algebra.FormallySmooth A L := by
  let := FractionRing.liftAlgebra A L
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing A) L
  have algebraic := hs.isAlgebraic_field
  have smooth : Algebra.FormallySmooth (FractionRing A) L :=
    .of_algebraicIndependent_of_isSeparable hs.1
  exact .comp A (FractionRing A) L
open MvPolynomial in
theorem AlgebraicIndependent.exists_derivation_apply_eq_of_isSeparable {ι : Type*}
    {z : ι → L} (hz : AlgebraicIndependent K z) [Algebra.IsSeparable (adjoin K (Set.range z)) L]
    (v : ι → L) : ∃ D : Derivation K L L, ∀ i, D (z i) = v i := by
  let A := MvPolynomial ι K
  let E := FractionRing A
  algebraize [(aeval (R := K) z).toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective A L).2 hz
  let := FractionRing.liftAlgebra A L
  have : Algebra.IsSeparable E L :=
    .of_equiv_equiv hz.aevalEquivField.symm.toRingEquiv (.refl L) (RingHom.ext hz.lift_reprField)
  have separable : Algebra.FormallyEtale E L := .of_isSeparable E L
  obtain ⟨D, hD : ∀ p, D (aeval z p) = mkDerivation K v p⟩ :=
    (Algebra.FormallySmooth.comp A E L).exists_derivation_extension L (mkDerivation K v)
  exact ⟨D, fun i ↦ by simpa using hD (X i)⟩
open MvPolynomial in
theorem Derivation.exists_apply_eq_of_algebraicIndependent {A ι : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra A L] {t : ι → L} (ht : AlgebraicIndependent A t) (v : ι → L) :
    ∃ D : Derivation A L L, ∀ i, D (t i) = v i := by
  algebraize [(aeval (R := A) t).toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial ι A) L).2 ht
  obtain ⟨D, hD : ∀ p, D (aeval t p) = mkDerivation A v p⟩ :=
    (Algebra.FormallySmooth.of_charZero _ L).exists_derivation_extension L (mkDerivation A v)
  exact ⟨D, fun i ↦ by simpa using hD (X i)⟩
section CharZero
variable [CharZero K]
theorem Derivation.exists_extension_of_ker {A : Type*} [CommRing A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L] (D : Derivation K A L) (kills : ∀ a, algebraMap A L a = 0 → D a = 0) :
    ∃ D' : Derivation K L L, ∀ a, D' (algebraMap A L a) = D a := by
  let B : Subalgebra A L := ⊥
  obtain ⟨δ, descends⟩ : ∃ δ : Derivation K B L, ∀ a, δ (algebraMap A B a) = D a :=
    D.exists_descend (Algebra.ofId A L).rangeRestrict_surjective (Ideal.span_eq _).symm
      fun a zero ↦ kills a (congrArg B.val zero)
  have := charZero_of_injective_algebraMap (algebraMap K B).injective
  obtain ⟨D', extension⟩ := (Algebra.FormallySmooth.of_charZero B L).exists_derivation_extension L δ
  exact ⟨D', fun a ↦ (extension _).trans (descends a)⟩
theorem Derivation.exists_extension_algHom {A : Type*} [CommRing A] [Algebra K A] (f : A →ₐ[K] L)
    (D : Derivation K A A)
    (injective : Function.Injective f := by simp [injective_iff_map_eq_zero]) :
    ∃ D' : Derivation K L L, ∀ a, D' (f a) = f (D a) := by
  algebraize [f.toRingHom]
  exact ((Algebra.linearMap A L).compDer D).exists_extension_of_ker fun a zero ↦ by
    simp [(map_eq_zero_iff f injective).1 zero]
end CharZero
section Extends
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] [Algebra R L] [Algebra F L]
def Derivation.Extends {S : Type*} [CommRing S] [Algebra S L] (D' : Derivation S L L) (D : Derivation R F F) :
    Prop :=
  ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)
variable [CharZero F] [IsScalarTower R F L] (D : Derivation R F F)
theorem Derivation.exists_extends {ι : Type*} {t : ι → L} (ht : AlgebraicIndependent F t) (v : ι → L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ ∀ i, D' (t i) = v i := by
  obtain ⟨D₀, extension⟩ := (Algebra.FormallySmooth.of_charZero F L).exists_derivation_extension L
    ((Algebra.linearMap F L).compDer D)
  obtain ⟨ε, value⟩ := exists_apply_eq_of_algebraicIndependent ht fun i ↦ v i - D₀ (t i)
  exact ⟨D₀ + ε.restrictScalars R, fun a ↦ by simpa using extension a, by simp [value]⟩
theorem Derivation.exists_extends_apply_eq {s : L} (hs : Transcendental F s) (b : L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ D' s = b := by
  simpa using D.exists_extends (t := fun _ : Unit ↦ s) (algebraicIndependent_unique_type_iff.2 hs)
    fun _ ↦ b
end Extends
section Uniqueness
variable {V : Type*} [AddCommGroup V] [Module L V] [Module K V] {s : Set L} {a : L}
theorem Derivation.apply_mem_intermediateField_adjoin (D : Derivation K L L)
    (hs : ∀ a ∈ s, D a ∈ adjoin K s) (ha : a ∈ adjoin K s) : D a ∈ adjoin K s := by
  induction ha using adjoin_induction <;> simp_all [D.leibniz_inv, add_mem, mul_mem, pow_mem]
theorem Derivation.apply_eq_zero_of_mem_adjoin (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : a ∈ adjoin K s) : D a = 0 := by
  induction ha using adjoin_induction <;> simp_all [D.leibniz_inv]
theorem Derivation.apply_eq_zero_of_isSeparable (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsSeparable (adjoin K s) a) : D a = 0 := by
  have kills (c : adjoin K s) : D c = 0 := D.apply_eq_zero_of_mem_adjoin hs c.2
  let p := minpoly (adjoin K s) a
  have chain : D (p.aeval a) = p.derivative.aeval a • D a :=
    (D.extendScalars (adjoin K s) kills).map_aeval p a
  simpa [p, ha.aeval_derivative_ne_zero (minpoly.aeval _ a)] using chain.symm
variable [CharZero K]
theorem Derivation.apply_eq_zero_of_isAlgebraic (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsAlgebraic (adjoin K s) a) : D a = 0 :=
  D.apply_eq_zero_of_isSeparable hs (minpoly.irreducible ha.isIntegral).separable
theorem Derivation.apply_eq_zero_of_mem_algebraicClosure (D : Derivation K L V)
    (ha : a ∈ algebraicClosure K L) : D a = 0 :=
  D.apply_eq_zero_of_isAlgebraic (s := ∅) nofun ((mem_algebraicClosure_iff.1 ha).tower_top _)
theorem FunctionField.derivation_ext {σ : Type*} {z : σ → L} (hz : IsTranscendenceBasis K z)
    {δ δ' : Derivation K L V} (h : ∀ i, δ (z i) = δ' (z i)) : δ = δ' :=
  ext fun a ↦ sub_eq_zero.1 <| (δ - δ').apply_eq_zero_of_isAlgebraic (by simp [h])
    (hz.isAlgebraic_field.isAlgebraic a)
theorem Derivation.extends_of_apply_eq {F σ : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] {z : σ → F} (hz : IsTranscendenceBasis K z) {D' : Derivation K L L}
    {D : Derivation K F F} (h : ∀ i, D' (algebraMap F L (z i)) = algebraMap F L (D (z i))) :
    D'.Extends D :=
  have he := FunctionField.derivation_ext hz (δ := D'.compAlgebraMap F)
    (δ' := (Algebra.linearMap F L).compDer D) h
  fun a ↦ congr($he a)
end Uniqueness
section CharZero
variable [CharZero K] {s : Set L} {a : L}
theorem Derivation.isAlgebraic_of_forall_apply_eq_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra A L] (ha : ∀ D : Derivation A L L, D a = 0) : IsAlgebraic A a := by
  by_contra transcendental
  obtain ⟨D, hD⟩ := exists_apply_eq_of_algebraicIndependent (t := fun _ : Unit ↦ a)
    (algebraicIndependent_unique_type_iff.2 transcendental) 1
  simpa [ha D] using hD ()
theorem Derivation.mem_range_of_forall_apply_eq_zero [IsIntegrallyClosedIn K L]
    (ha : ∀ D : Derivation K L L, D a = 0) : a ∈ Set.range (algebraMap K L) :=
  IsIntegrallyClosedIn.isIntegral_iff.1 (isAlgebraic_of_forall_apply_eq_zero ha).isIntegral
theorem Derivation.isAlgebraic_adjoin_iff :
    IsAlgebraic (adjoin K s) a ↔ ∀ D : Derivation K L L, (∀ x ∈ s, D x = 0) → D a = 0 := by
  refine ⟨fun ha D hs ↦ D.apply_eq_zero_of_isAlgebraic hs ha, fun detect ↦ ?_⟩
  refine isAlgebraic_of_forall_apply_eq_zero fun D ↦ detect (D.restrictScalars K) fun x hx ↦ ?_
  exact D.map_algebraMap ⟨x, subset_adjoin K s hx⟩
end CharZero
open Filter in
theorem Derivation.exists_apply_eq_eventual_value {α : Type*} (𝓕 : Filter α) [𝓕.NeBot]
    (d : α → Derivation K L L) :
    ∃ D : Derivation K L L, ∀ a c, (∀ᶠ i in 𝓕, d i a = c) → D a = c := by
  obtain ⟨φ, one⟩ : ∃ φ : Module.Dual L (𝓕.Germ L), φ 1 = 1 :=
    Module.Projective.exists_dual_eq_one L one_ne_zero
  let germ : (α → L) →ₗ[L] 𝓕.Germ L := ⟨⟨(↑), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let D : Derivation K L (α → L) :=
    .mk' (.pi fun i ↦ d i) fun a b ↦ funext fun i ↦ (d i).leibniz a b
  refine ⟨(φ ∘ₗ germ).compDer D, fun a c eq ↦ ?_⟩
  calc φ (d · a :) = φ (c • 1) := congrArg φ (Germ.coe_eq.2 (eq.mono (by simp)))
    _ = c := by simp [one]
end
theorem Submodule.le_of_forall_derivation {ι : Type*} [CharZero K] [IsIntegrallyClosedIn K L]
    [Finite ι] {V W : Submodule L (ι → L)} (stable : ∀ D : Derivation K L L, ∀ v ∈ V, D ∘ v ∈ V)
    (hW : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W :=
  le_of_stable_of_forall_algebraMap_comp_mem (fun D : Derivation K L L ↦ (D : L →+ L))
    (fun _ hc ↦ Derivation.mem_range_of_forall_apply_eq_zero (by simpa using hc)) stable hW
section Constants
variable {R A Ω : Type*} [CommRing R] [Field A] [Field Ω] [Algebra R Ω] [Algebra K A]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower K A Ω]
theorem IntermediateField.linearDisjoint_of_forall_derivation_extends [CharZero K]
    [IsIntegrallyClosedIn K A] {W : IntermediateField K Ω}
    (extend : ∀ δ : Derivation K A A, ∃ Δ : Derivation R Ω Ω, Δ.Extends δ ∧ ∀ w ∈ W, Δ w = 0) :
    W.LinearDisjoint A := by
  let e := Module.Basis.ofVectorSpace K W
  have independent : LinearIndependent K (W.val ∘ e) :=
    LinearIndependent.algebraMap_comp_iff.2 e.linearIndependent
  have constants (c) (hc : ∀ δ : Derivation K A A, δ c = 0) : c ∈ Set.range (algebraMap K A) :=
    Derivation.mem_range_of_forall_apply_eq_zero hc
  refine .of_basis_left e <| independent.of_forall_relation_stable
    (fun δ : Derivation K A A ↦ (δ : A →+ A)) (by simpa using constants) fun δ s v relation ↦ ?_
  obtain ⟨Δ, extension, kills⟩ := extend δ
  simpa [Algebra.smul_def, extension _, kills _ (e _).2, mul_comm] using congr(Δ $relation)
end Constants
section Transversal
open Algebra KaehlerDifferential TensorProduct
variable (R : Type*) {A Ω : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Field Ω]
  [Algebra R A] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra A Ω] [IsScalarTower R A Ω]
theorem Derivation.exists_apply_eq_one_of_notMem_ker_sq
    (surjective : Function.Surjective (algebraMap A Ω)) {ξ : A}
    (mem : ξ ∈ RingHom.ker (algebraMap A Ω))
    (notMem : ξ ∉ RingHom.ker (algebraMap A Ω) ^ 2) : ∃ D : Derivation R A Ω, D ξ = 1 := by
  have smooth := FormallySmooth.of_charZero R Ω
  let P : Extension R Ω := ⟨A, _, Function.surjInv_eq surjective⟩
  have injective : Function.Injective P.cotangentComplex :=
    P.subsingleton_h1Cotangent.1 (Extension.H1Cotangent.map_defaultHom_surjective P).subsingleton
  have class_ne : Extension.Cotangent.mk (P := P) ⟨ξ, mem⟩ ≠ 0 :=
    mt (Extension.Cotangent.mk_eq_zero_iff _).1 notMem
  have differential_ne : (1 : Ω) ⊗ₜ[A] D R A ξ ≠ 0 := (map_ne_zero_iff _ injective).2 class_ne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one Ω differential_ne
  exact ⟨(φ.restrictScalars A ∘ₗ TensorProduct.mk A Ω _ 1).compDer (D R A), hφ⟩
end Transversal
end

-- Lib.Field.LinearDisjointness.Basic
section
open IntermediateField Module Set
open Submodule (span)
open scoped TensorProduct
namespace Submodule
variable {K A C M : Type*} [Field K] [Field A] [CommRing C] [Field M] [Algebra K A] [Algebra K M]
  [Algebra A M] [IsScalarTower K A M] [Algebra C M] {x : M}
omit [Algebra K A] [Algebra K M] [IsScalarTower K A M] in
theorem smul_algebraMap_comm (t : C) (a : A) : t • algebraMap A M a = a • algebraMap C M t := by
  simp only [Algebra.smul_def, mul_comm]
omit [Algebra K M] [IsScalarTower K A M] in
theorem apply_mem_span_of_forall_mem_one {ρ : Dual A M}
    (values : ∀ t : C, ρ (algebraMap C M t) ∈ (1 : Submodule K A)) (S : Set A) (y : M)
    (hy : y ∈ span C (algebraMap A M '' S)) : ρ y ∈ span K S := by
  obtain ⟨_, subset, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [smul_algebraMap_comm, map_smul, ← mul_one (span K S)]
  exact mul_mem_mul (subset_span (subset a.2)) (values (t a))
variable (disjoint : (adjoin K (range (algebraMap C M))).LinearDisjoint A)
include disjoint
theorem exists_basis_repr_mem_span (T : Set C) : ∃ (ι : Set M) (e : Basis ι A M),
    (∀ i S, ∀ x ∈ span C (algebraMap A M '' S), e.repr x i ∈ span K S) ∧
    ∀ x ∈ span A (algebraMap C M '' T), ∀ i ∈ (e.repr x).support, e i ∈ algebraMap C M '' T := by
  obtain ⟨b₀, subset₀, -, spans₀, independent₀⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K (algebraMap C M)) T.empty_subset
  obtain ⟨b, -, le, spans, independent⟩ :=
    exists_linearIndepOn_extension independent₀ b₀.subset_univ
  have over_A : LinearIndepOn A (algebraMap C M) b :=
    disjoint.linearIndependent_left (a := fun t : b ↦ ⟨_, subset_adjoin K _ ⟨t, rfl⟩⟩)
      (.of_comp (IntermediateField.val _).toLinearMap independent)
  let e := Basis.extend over_A.id_image
  have part : algebraMap C M '' b ⊆ range e := by simp [e, LinearIndepOn.subset_extend]
  have rational (t : C) : algebraMap C M t ∈ span K (range e) :=
    span_mono part (spans ⟨t, trivial, rfl⟩)
  have values (i) (t : C) : e.coord i (algebraMap C M t) ∈ (1 : Submodule K A) :=
    mem_one.2 ((e.mem_span_iff_repr_mem K _).1 (rational t) i)
  let J := e ⁻¹' (algebraMap C M '' T)
  have adapted : algebraMap C M '' T ⊆ span A (e '' J) := by
    grw [spans₀, span_subset_span K A, image_preimage_eq_inter_range]
    exact span_mono (subset_inter (image_mono subset₀) ((image_mono le).trans part))
  exact ⟨_, e, fun i ↦ apply_mem_span_of_forall_mem_one (values i),
    fun x hx i hi ↦ e.repr_support_subset_of_mem_span J (span_le.2 adapted hx) hi⟩
theorem exists_dual_apply_ne_zero {T : Set C} (notMem : x ∉ span A (algebraMap C M '' T)) :
    ∃ ρ : Dual A M, ρ x ≠ 0 ∧ (∀ t ∈ T, ρ (algebraMap C M t) = 0) ∧
      ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint T
  obtain ⟨i, ne, outside⟩ : ∃ i ∈ (e.repr x).support, e i ∉ algebraMap C M '' T := by
    by_contra! inside
    exact notMem (span_mono (forall_mem_image.2 inside) (e.mem_span_repr_support x))
  refine ⟨e.coord i, by simpa using ne, fun t ht ↦ ?_, values i⟩
  simpa using mt (adapted _ (subset_span ⟨t, ht, rfl⟩) i) outside
theorem exists_dual_apply_one :
    ∃ ρ : Dual A M, ρ 1 = 1 ∧ ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint {1}
  obtain ⟨i, occurs⟩ := Finsupp.support_nonempty_iff.2 (e.repr.map_ne_zero_iff.2 one_ne_zero)
  have one : e i = 1 := by simpa using adapted 1 (by simp) i occurs
  exact ⟨e.coord i, by simp [← one], values i⟩
theorem mem_span_of_algebraMap_mem_span {a : A} {S : Set A}
    (ha : algebraMap A M a ∈ span C (algebraMap A M '' S)) : a ∈ span K S := by
  obtain ⟨ρ, one, values⟩ := exists_dual_apply_one disjoint
  simpa [Algebra.algebraMap_eq_smul_one, one] using values S _ ha
theorem mem_span_image_of_forall_mul_mem {g : A} (ne : g ≠ 0) {S T : Set A}
    (hx : g • x ∈ span C (algebraMap A M '' S)) (contains : ∀ a, (∀ (μ : A) (V : Submodule K A),
      μ • x ∈ span C (algebraMap A M '' V) → μ * a ∈ V) → a ∈ T) :
    x ∈ span C (algebraMap A M '' T) := by
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint univ
  have combination : x ∈ span A (algebraMap C M '' univ) := by
    obtain ⟨_, -, t, eq⟩ := (mem_span_image_iff_exists_fun _).1 hx
    rw [← smul_mem_iff _ ne, ← eq]
    simp only [smul_algebraMap_comm]
    exact sum_mem fun a _ ↦ smul_mem _ _ (subset_span ⟨_, trivial, rfl⟩)
  have mem (i) : e.repr x i ∈ T := contains _ fun μ V bound ↦ by simpa using values i V _ bound
  rw [← e.linearCombination_repr x]
  refine sum_mem fun i hi ↦ ?_
  obtain ⟨t, -, eq⟩ := adapted x combination i hi
  simpa [← eq, ← smul_algebraMap_comm] using smul_mem _ t (subset_span (mem_image_of_mem _ (mem i)))
theorem mem_span_image_iInf {ι : Type*} {V : ι → Submodule K A} {S : Set A}
    (hx : x ∈ span C (algebraMap A M '' S)) (each : ∀ i, x ∈ span C (algebraMap A M '' V i)) :
    x ∈ span C (algebraMap A M '' ↑(⨅ i, V i)) :=
  mem_span_image_of_forall_mul_mem disjoint one_ne_zero (by simpa) fun a bounded ↦
    (mem_iInf V).2 fun i ↦ by simpa using bounded 1 (V i) (by simpa using each i)
end Submodule
section
namespace Field
end Field
open Field
variable {k F K L F' L' : Type*} [Field k] [Field F] [Field K] [Field L] [Field F'] [Field L']
variable [Algebra k K] [Algebra F L]
section
namespace Field.IsDisjointCompositum
end Field.IsDisjointCompositum
open Field.IsDisjointCompositum
variable {a : k →+* F} {φ : K →+* L}
theorem Field.IsDisjointCompositum.refl : IsDisjointCompositum (.id k) (.id K) :=
  ⟨rfl, fun _ _ independent ↦ independent, by simp⟩
section Linear
variable (h : IsDisjointCompositum a φ)
include h
theorem Field.IsDisjointCompositum.commutes (t : k) : φ (algebraMap k K t) = algebraMap F L (a t) :=
  RingHom.congr_fun h.comp_eq t
theorem Field.IsDisjointCompositum.apply_smul (t : k) (x : K) : φ (t • x) = a t • φ x := by
  simp [Algebra.smul_def, h.commutes]
theorem Field.IsDisjointCompositum.linearIndependent {ι : Type*} {x : ι → K} (hx : LinearIndependent k x) :
    LinearIndependent F (φ ∘ x) := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  rw [← linearIndependent_equiv s.equivFin.symm]
  exact h.linearIndependent_fin _ _ <|
    hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)
theorem Field.IsDisjointCompositum.algebraicIndependent {ι : Type*} {x : ι → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent F (φ ∘ x) := by
  rw [algebraicIndependent_iff_linearIndependent_monomials] at hx ⊢
  simpa [Function.comp_def, map_finsuppProd] using h.linearIndependent hx
theorem Field.IsDisjointCompositum.transcendental {t : K} (ht : Transcendental k t) : Transcendental F (φ t) := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ _)] at ht ⊢
  exact h.algebraicIndependent ht
theorem Field.IsDisjointCompositum.adjoin_image_eq_top {S : Set K} (top : adjoin k S = ⊤) : adjoin F (φ '' S) = ⊤ := by
  algebraize [a, (algebraMap F L).comp a]
  exact (adjoin_image_of_adjoin_eq_top ⟨φ, h.commutes⟩ top).trans h.adjoin_eq_top
theorem Field.IsDisjointCompositum.isTranscendenceBasis {ι : Type*} {x : ι → K} (hx : IsTranscendenceBasis k x) :
    IsTranscendenceBasis F (φ ∘ x) := by
  algebraize [a, (algebraMap F L).comp a]
  refine (h.algebraicIndependent hx.1).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  exact Subalgebra.isAlgebraic_of_adjoin_eq_top _ h.adjoin_eq_top <| forall_mem_range.2 <|
    hx.isAlgebraic_apply ⟨φ, h.commutes⟩ _ fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
end Linear
section LinearDisjoint
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L}
theorem AlgHom.linearDisjoint_fieldRange {ι : Type*} (v : Basis ι k K)
    (independent : LinearIndependent F (j ∘ v)) : j.fieldRange.LinearDisjoint F :=
  .of_basis_left (v.map j.equivFieldRange.toLinearEquiv) independent
theorem Field.IsDisjointCompositum.of_linearDisjoint (disjoint : j.fieldRange.LinearDisjoint F)
    (top : adjoin F (range j) = ⊤) : IsDisjointCompositum (algebraMap k F) (j : K →+* L) where
  comp_eq := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  linearIndependent_fin _ _ hx :=
    disjoint.linearIndependent_left (hx.map' _ j.equivFieldRange.toLinearEquiv.ker)
  adjoin_eq_top := top
end LinearDisjoint
theorem Field.IsDisjointCompositum.symm [Algebra k F] [Algebra K L]
    (h : IsDisjointCompositum (algebraMap k F) (algebraMap K L)) :
    IsDisjointCompositum (algebraMap k K) (algebraMap F L) := by
  algebraize [(algebraMap F L).comp (algebraMap k F)]
  have : IsScalarTower k K L := .of_algebraMap_eq' h.comp_eq.symm
  let v := Basis.ofVectorSpace k K
  have disjoint : (IsScalarTower.toAlgHom k K L).fieldRange.LinearDisjoint F :=
    AlgHom.linearDisjoint_fieldRange v (h.linearIndependent v.linearIndependent)
  exact of_linearDisjoint disjoint.symm' (adjoin_range_algebraMap_comm h.adjoin_eq_top)
section Tensor
variable [Algebra k F] (h : IsDisjointCompositum (algebraMap k F) φ)
include h
theorem Field.IsDisjointCompositum.exists_algHom_tensorProduct_injective :
    ∃ μ : F ⊗[k] K →ₐ[F] L, Function.Injective μ ∧ ∀ t x, μ (t ⊗ₜ x) = algebraMap F L t * φ x := by
  algebraize [(algebraMap F L).comp (algebraMap k F)]
  let μ : F ⊗[k] K →ₐ[F] L :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F L) ⟨φ, h.commutes⟩
  let v := Basis.ofVectorSpace k K
  refine ⟨μ, μ.toLinearMap.injective_of_linearIndependent (v.baseChange F).span_eq ?_,
    fun _ _ ↦ rfl⟩
  simpa [Function.comp_def, μ] using h.linearIndependent v.linearIndependent
variable [Algebra.IsAlgebraic k F]
theorem Field.IsDisjointCompositum.exists_algEquiv :
    ∃ e : F ⊗[k] K ≃ₐ[F] L, ∀ t x, e (t ⊗ₜ x) = algebraMap F L t * φ x := by
  obtain ⟨μ, injective, hμ⟩ := h.exists_algHom_tensorProduct_injective
  have := injective.isDomain μ.toRingHom
  let := (Algebra.TensorProduct.isField_of_isAlgebraic k F K (.inl ‹_›)).toField
  have onto : μ.fieldRange = ⊤ := eq_top_mono
    (adjoin_le_iff.2 (range_subset_iff.2 fun x ↦ ⟨1 ⊗ₜ x, by simp [hμ]⟩)) h.adjoin_eq_top
  exact ⟨.ofBijective μ ⟨injective, AlgHom.fieldRange_eq_top.1 onto⟩, hμ⟩
theorem Field.IsDisjointCompositum.exists_ringEquiv_extends (γ : F ≃ₐ[k] F) : ∃ τ : L ≃+* L,
    (∀ t, τ (algebraMap F L t) = algebraMap F L (γ t)) ∧ ∀ x, τ (φ x) = φ x := by
  obtain ⟨e, he⟩ := h.exists_algEquiv
  let e₀ := e.toRingEquiv
  let τ := e₀.symm.trans ((Algebra.TensorProduct.congr γ .refl).toRingEquiv.trans e₀)
  have product (t x) : τ (algebraMap F L t * φ x) = algebraMap F L (γ t) * φ x := by
    simp [← he, τ, e₀]
  exact ⟨τ, (by simpa using product · 1), (by simpa using product 1 ·)⟩
theorem Field.IsDisjointCompositum.exists_lift [Algebra F F'] [Algebra F' L'] {ψ : K →+* L'}
    (h' : IsDisjointCompositum ((algebraMap F F').comp (algebraMap k F)) ψ) :
    ∃ φ' : L →+* L', IsDisjointCompositum (algebraMap F F') φ' ∧ φ'.comp φ = ψ := by
  algebraize [(algebraMap F' L').comp (algebraMap F F'),
    ((algebraMap F' L').comp (algebraMap F F')).comp (algebraMap k F)]
  obtain ⟨e, he⟩ := h.exists_algEquiv
  let j : L →ₐ[F] L' := (AlgHom.liftEquiv k F K L' ⟨ψ, h'.commutes⟩).comp e.symm
  have extension (x) : j (φ x) = ψ x := by simp [j, show φ x = e (1 ⊗ₜ x) by simp [he]]
  let v := Basis.ofVectorSpace k K
  let w := (v.baseChange F).map e.toLinearEquiv
  have image : j ∘ w = ψ ∘ v := funext fun i ↦ by simp [w, he, extension]
  have disjoint : j.fieldRange.LinearDisjoint F' :=
    j.linearDisjoint_fieldRange w (image ▸ h'.linearIndependent v.linearIndependent)
  have top : adjoin F' (range j) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_subset_iff.2 fun x ↦ ⟨_, extension x⟩)) h'.adjoin_eq_top
  exact ⟨j, of_linearDisjoint disjoint top, RingHom.ext extension⟩
end Tensor
end
end
end

-- Lib.Field.LinearDisjointness.FibrePower
section
open IntermediateField Set Function
open IsScalarTower (toAlgHom)
theorem IsIntegrallyClosedIn.trans (k F L : Type*) [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [IsIntegrallyClosedIn k F]
    [IsIntegrallyClosedIn F L] : IsIntegrallyClosedIn k L :=
  IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn k k F L
namespace FunctionField
section Regular
variable {k K F L σ : Type*} [Field k] [CharZero k] [Field K] [Field F] [Field L] [Algebra k K]
  [Algebra k F] [IsIntegrallyClosedIn k K]
theorem linearDisjoint_of_algebraicIndependent [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    {j : K →ₐ[k] L} {z : σ → K} (hz : IsTranscendenceBasis k z)
    (indep : AlgebraicIndependent F (j ∘ z)) : j.fieldRange.LinearDisjoint F := by
  have : CharZero F := Algebra.charZero_of_charZero k F
  algebraize [j.toRingHom]
  refine (linearDisjoint_of_forall_derivation_extends (R := F) (A := K) fun δ ↦ ?_).symm'
  obtain ⟨Δ, hΔ⟩ := Derivation.exists_apply_eq_of_algebraicIndependent indep fun i ↦ j (δ (z i))
  exact ⟨Δ, Derivation.extends_of_apply_eq hz (D' := Δ.restrictScalars k) hΔ, by simp⟩
instance : IsDomain (TensorProduct k F K) := by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  have indep := MvPolynomial.algebraicIndependent_X_algebraicClosure σ F
  obtain ⟨j, hj⟩ := hz.exists_algHom_comp_eq (indep.restrictScalars (algebraMap k F).injective)
  have disjoint : j.fieldRange.LinearDisjoint F :=
    linearDisjoint_of_algebraicIndependent hz (hj ▸ indep)
  exact (linearDisjoint_iff'.2 (.symm disjoint)).isDomain'
end Regular
variable {k F R L I A B κ : Type} [Field k] [Field F] [Field R] [Field L] [Algebra k R]
  [Algebra k L] [Algebra F L] {ι : I → R →ₐ[k] L} {y : κ → R}
variable (F ι) in
def IsFreeFamily : Prop :=
  ∀ ⦃κ : Type⦄ ⦃z : κ → R⦄, IsTranscendenceBasis k z →
    AlgebraicIndependent F fun p : I × κ ↦ ι p.1 (z p.2)
variable (F ι) in
structure IsFibrePower : Prop where
  adjoin_eq_top : adjoin F (⋃ i, range (ι i)) = ⊤
  isFreeFamily : IsFreeFamily F ι
theorem IsFreeFamily.comp (h : IsFreeFamily F ι) {e : A → I} (he : Injective e) :
    IsFreeFamily F (ι ∘ e) :=
  fun _ _ hz ↦ (h hz).comp (Prod.map e id) (he.prodMap injective_id)
variable [Algebra k F] [IsScalarTower k F L]
theorem IsFreeFamily.restrictScalars (h : IsFreeFamily F ι) : IsFreeFamily k ι :=
  fun _ _ hz ↦ (h hz).restrictScalars (algebraMap k F).injective
theorem isAlgebraic_of_mem_adjoin_iUnion (hy : IsTranscendenceBasis k y) {a : L}
    (ha : a ∈ adjoin F (⋃ i, range (ι i))) :
    IsAlgebraic (Algebra.adjoin F (range fun p : I × κ ↦ ι p.1 (y p.2))) a :=
  (IsAlgebraic.of_mem ha).of_intermediateField_adjoin <| forall_mem_iUnion.2 fun i ↦
    forall_mem_range.2 <| hy.isAlgebraic_apply (ι i) _ fun c ↦ Algebra.subset_adjoin ⟨(i, c), rfl⟩
theorem IsFreeFamily.of_isTranscendenceBasis [Finite I] [Finite κ] (hy : IsTranscendenceBasis k y)
    (indep : AlgebraicIndependent F fun p : I × κ ↦ ι p.1 (y p.2)) : IsFreeFamily F ι := by
  intro σ z hz
  obtain ⟨e⟩ : Nonempty (σ ≃ κ) := Cardinal.eq.1 (hz.cardinalMk_eq hy)
  have := e.finite_iff.2 ‹_›
  refine indep.of_isAlgebraic_of_card_le (fun (i, _) ↦ ?_)
    (Nat.card_congr ((Equiv.refl I).prodCongr e)).le
  exact isAlgebraic_of_mem_adjoin_iUnion hz (subset_adjoin F _ (mem_iUnion_of_mem i ⟨_, rfl⟩))
theorem IsFreeFamily.exists_isFibrePower (h : IsFreeFamily F ι) :
    ∃ ι' : I → R →ₐ[k] adjoin F (⋃ i, range (ι i)), IsFibrePower F ι' ∧
      ∀ i a, (ι' i a : L) = ι i a := by
  set E := adjoin F (⋃ i, range (ι i))
  let ι' (i : I) : R →ₐ[k] E := (ι i).codRestrict (E.toSubalgebra.restrictScalars k) fun a ↦
    subset_adjoin F _ (mem_iUnion.2 ⟨i, a, rfl⟩)
  have top : adjoin F (⋃ i, range (ι' i)) = ⊤ := by
    simp only [adjoin_eq_top_iff_image_val, image_iUnion, ← range_comp]
    rfl
  exact ⟨ι', ⟨top, fun _ _ hz ↦ .of_comp E.val (h hz)⟩, fun _ _ ↦ rfl⟩
variable (F I) in
theorem exists_isFreeFamily [Finite I] (fg : Algebra.EssFiniteType k R) :
    ∃ ι : I → R →ₐ[k] UniversalDomain F, IsFreeFamily F ι := by
  obtain ⟨y, hy⟩ := exists_finset_isTranscendenceBasis k R
  obtain ⟨e, injective⟩ := Countable.exists_injective_nat (I × y)
  have indep := (MvPolynomial.algebraicIndependent_X_algebraicClosure ℕ F).comp e injective
  have over_k := indep.restrictScalars (algebraMap k F).injective
  choose ι hι using fun i ↦ hy.exists_algHom_comp_eq
    (over_k.comp (Prod.mk i) (Prod.mk_right_injective i))
  refine ⟨ι, .of_isTranscendenceBasis hy ?_⟩
  convert indep using 2 with p
  exact congrFun (hι p.1) p.2
variable (I) in
theorem exists_isFibrePower [Finite I] (fg : Algebra.EssFiniteType k R) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ι : I → R →ₐ[k] L), IsFibrePower k ι :=
  have ⟨_, free⟩ := exists_isFreeFamily k I fg
  have ⟨ι, h, _⟩ := free.exists_isFibrePower
  ⟨_, _, _, ι, h⟩
section Tower
variable {E : Type} [Field E] [Algebra E L] {g : A → I} {f : B → I}
theorem IsFreeFamily.tower_top (h : IsFreeFamily F ι)
    (mem : ∀ c, algebraMap E L c ∈ adjoin F (⋃ a, range (ι (g a)))) (hf : Injective f)
    (disjoint : Disjoint (range g) (range f)) : IsFreeFamily E (ι ∘ f) := by
  intro κ z hz
  let x (p : I × κ) := ι p.1 (z p.2)
  have apart : Disjoint (range (Prod.map g (id : κ → κ))) (range (Prod.map f id)) := by
    simp [range_prodMap, disjoint_prod, disjoint]
  have indep : AlgebraicIndependent (Algebra.adjoin F (range (x ∘ Prod.map g id)))
      (x ∘ Prod.map f id) := by
    rw [range_comp]
    exact ((h hz).adjoin_of_disjoint apart).comp (rangeFactorization _)
      (rangeFactorization_injective.2 (hf.prodMap injective_id))
  exact indep.of_forall_isAlgebraic fun c ↦
    isAlgebraic_of_mem_adjoin_iUnion (ι := ι ∘ g) hz (mem c)
theorem IsFreeFamily.over_copy [Algebra R L] [IsScalarTower k R L] (h : IsFreeFamily k ι) {i : I}
    (inclusion : ∀ a, ι i a = algebraMap R L a) (hf : Injective f) (notMem : i ∉ range f) :
    IsFreeFamily R (ι ∘ f) :=
  h.tower_top (g := fun _ : Unit ↦ i)
    (fun a ↦ subset_adjoin _ _ (mem_iUnion_of_mem () ⟨a, inclusion a⟩)) hf (by simpa using notMem)
theorem IsFibrePower.tower_top [Algebra F E] [IsScalarTower F E L] (h : IsFibrePower F ι)
    (hE : (toAlgHom F E L).fieldRange = adjoin F (⋃ a, range (ι (g a))))
    (split : Bijective (Sum.elim f g)) : IsFibrePower E (ι ∘ f) where
  isFreeFamily :=
    have ⟨hf, _, ne⟩ := Sum.elim_injective.1 split.1
    h.isFreeFamily.tower_top (fun c ↦ hE.le ⟨c, rfl⟩) hf (disjoint_range_iff.2 ne).symm
  adjoin_eq_top := by
    rw [← restrictScalars_eq_top_iff (K := F), eq_top_iff, ← h.adjoin_eq_top, adjoin_le_iff]
    refine iUnion_subset fun i x mem ↦ ?_
    obtain ⟨b | a, rfl⟩ := split.2 i
    · exact subset_adjoin E _ (mem_iUnion_of_mem b mem)
    · exact (adjoin E _).set_range_subset (hE.ge (subset_adjoin F _ (mem_iUnion_of_mem a mem)))
end Tower
namespace IsFibrePower
variable (h : IsFibrePower F ι)
include h
theorem isTranscendenceBasis (hy : IsTranscendenceBasis k y) :
    IsTranscendenceBasis F fun p : I × κ ↦ ι p.1 (y p.2) :=
  (h.isFreeFamily hy).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun _ ↦ isAlgebraic_of_mem_adjoin_iUnion hy (h.adjoin_eq_top.ge mem_top)⟩
theorem adjoin_range_eq_top (top : adjoin k (range y) = ⊤) :
    adjoin F (range fun p : I × κ ↦ ι p.1 (y p.2)) = ⊤ := by
  refine eq_top_mono (adjoin_le_iff.2 (iUnion_subset fun i ↦ adjoin_le_iff.1 ?_)) h.adjoin_eq_top
  rw [← adjoin_range_comp_of_adjoin_eq_top _ top]
  exact adjoin.mono _ _ _ (range_subset_iff.2 fun c ↦ ⟨(i, c), rfl⟩)
theorem fg [Finite I] (fg : Algebra.EssFiniteType k R) : Algebra.EssFiniteType F L :=
  have ⟨s, hs⟩ := fg_top k R
  .of_adjoin_eq_top (finite_range _) (h.adjoin_range_eq_top (y := ((↑) : s → R)) (by simpa))
end IsFibrePower
variable [CharZero k] [IsIntegrallyClosedIn k R]
theorem IsFreeFamily.linearDisjoint_fieldRange (h : IsFreeFamily F ι) (i : I) :
    (ι i).fieldRange.LinearDisjoint F :=
  have ⟨_, basis⟩ := exists_isTranscendenceBasis k R
  linearDisjoint_of_algebraicIndependent basis
    ((h basis).comp (Prod.mk i) (Prod.mk_right_injective i))
theorem IsFreeFamily.linearDisjoint_adjoin (h : IsFreeFamily F ι) {g : A → I} {i : I}
    (notMem : i ∉ range g) :
    (ι i).fieldRange.LinearDisjoint (adjoin F (⋃ a, range (ι (g a)))) :=
  (h.tower_top (f := fun _ : Unit ↦ i) (·.2) (injective_of_subsingleton _)
    (by simpa using notMem)).linearDisjoint_fieldRange ()
variable [Finite I] {M : Type} [Field M] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
theorem IsFreeFamily.specializesOver (h : IsFreeFamily F ι) {y : I → κ → R} {p : I → κ → M}
    (spec : ∀ i, SpecializesOver k (y i) (p i)) :
    SpecializesOver F (uncurry fun i ↦ ι i ∘ y i) (uncurry p) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    simpa [comp_def, uncurry_def] using (ih (h.comp e.injective) (spec <| e ·)).comp
      (Prod.map e.symm id)
  | h_empty => exact algebraicIndependent_empty_type.specializesOver _
  | @h_option J _ ih =>
    let E := adjoin F (⋃ j : J, range (ι j))
    have disjoint : (ι none).fieldRange.LinearDisjoint E := h.linearDisjoint_adjoin (by simp)
    let x := uncurry fun j : J ↦ ι j ∘ y j
    have mem (q) : x q ∈ E := subset_adjoin F _ (mem_iUnion.2 ⟨q.1, _, rfl⟩)
    have others : SpecializesOver F x (uncurry (p ·)) :=
      ih (h.comp (Option.some_injective J)) (spec ·)
    have last : SpecializesOver k (ι none ∘ y none) (p none) :=
      .trans (.of_injective _ _ (ι none).injective) (spec none)
    have joint := others.sumElim_of_linearDisjoint last E.val.range disjoint
      (by simpa [range_subset_iff] using mem) (range_comp_subset_range ..)
    convert joint.comp (Sum.swap ∘ optionProdEquiv) <;> ext ⟨_ | _, _⟩ <;> rfl
theorem IsFibrePower.exists_algHom (h : IsFibrePower F ι) {ι' : I → R →ₐ[k] M}
    (free : IsFreeFamily F ι') :
    ∃ α : L →ₐ[F] M, ∀ i a, α (ι i a) = ι' i a := by
  obtain ⟨α, hα⟩ := SpecializesOver.exists_algHom_comp_eq
    (h.isFreeFamily.specializesOver fun i ↦ .algHom_comp id (ι' i))
    (free.specializesOver fun i ↦ .algHom_comp id (ι i)) (h.adjoin_range_eq_top (y := id) (by simp))
  exact ⟨α, fun i a ↦ congrFun hα (i, a)⟩
theorem IsFibrePower.isIntegrallyClosedIn (h : IsFibrePower F ι) : IsIntegrallyClosedIn F L := by
  have : CharZero F := Algebra.charZero_of_charZero k F
  let E := algebraicClosure F L
  have free : IsFreeFamily E ι := fun _ _ hz ↦ (h.isFreeFamily hz).extendScalars E
  have : IsScalarTower k E (AlgebraicClosure L) := .to₁₂₄ k E L _
  have joint (g : L →ₐ[F] AlgebraicClosure L) :
      SpecializesOver E (uncurry (ι · ∘ id)) (uncurry (g ∘ ι ·)) :=
    free.specializesOver fun i ↦ .algHom_comp id ((g.restrictScalars k).comp (ι i))
  exact .of_forall_specializesOver_conjugate E (.id ..) (h.adjoin_range_eq_top (y := id) (by simp))
    joint
omit [Finite I] in
theorem IsFibrePower.exists_isFreeFamily [Fintype I] [Fintype A] (h : IsFibrePower F ι)
    (fg : Algebra.EssFiniteType k R) {ι' : A → R →ₐ[k] M} (free : IsFreeFamily F ι') {g : ℕ}
    (many : g * Fintype.card I ≤ Fintype.card A) :
    ∃ α : Fin g → L →ₐ[F] M, IsFreeFamily F α ∧
      ∀ l, ∃ e : I ↪ A, ∀ i x, α l (ι i x) = ι' (e i) x := by
  obtain ⟨d⟩ : Nonempty (Fin g × I ↪ A) := Embedding.nonempty_of_card_le (by simpa)
  let e (l) := (Embedding.sectR l I).trans d
  choose α hα using fun l ↦ h.exists_algHom (free.comp (e l).injective)
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis k R
  have indep : AlgebraicIndependent F fun p : Fin g × I × t ↦ ι' (d (p.1, p.2.1)) p.2.2 :=
    (free.comp d.injective ht).comp (Equiv.prodAssoc ..).symm (Equiv.injective _)
  refine ⟨α, .of_isTranscendenceBasis (h.isTranscendenceBasis ht) ?_, fun l ↦ ⟨e l, hα l⟩⟩
  simpa only [hα] using! indep
end FunctionField
end

-- Lib.Field.Ultraproduct
section
open Filter
noncomputable section
section
namespace Ultrafilter
end Ultrafilter
open Ultrafilter
theorem Ultrafilter.eventually_forall_iff_forall_pi_eventually {ι : Type*} {α : ι → Type*} [∀ i, Nonempty (α i)]
    {U : Ultrafilter ι}
    {P : ∀ i, α i → Prop} : (∀ᶠ i in U, ∀ x, P i x) ↔ ∀ x : ∀ i, α i, ∀ᶠ i in U, P i (x i) := by
  simpa [← eventually_not] using (skolem (F := U) (P := fun i x ↦ ¬P i x)).not
variable {ι : Type*} (U : Ultrafilter ι) (R : ι → Type*)
def Ultrafilter.eventuallyEqCon [∀ i, CommRing (R i)] : RingCon (∀ i, R i) where
  __ := productSetoid U R
  add' h h' := (h.and h').mono fun _ h ↦ congrArg₂ (· + ·) h.1 h.2
  mul' h h' := (h.and h').mono fun _ h ↦ congrArg₂ (· * ·) h.1 h.2
section
namespace Ultrafilter.Ultraproduct
end Ultrafilter.Ultraproduct
open Ultrafilter.Ultraproduct
section Ring
variable [∀ i, CommRing (R i)]
instance : CommRing (U.Product R) :=
  inferInstanceAs (CommRing (U.eventuallyEqCon R).Quotient)
variable {R}
def Ultrafilter.classOf : (∀ i, R i) →+* U.Product R :=
  (U.eventuallyEqCon R).mk'
theorem Ultrafilter.Ultraproduct.classOf_surjective : Function.Surjective (U.classOf (R := R)) :=
  RingCon.mk'_surjective _
variable {U} in
theorem Ultrafilter.Ultraproduct.classOf_eq_iff {a b : ∀ i, R i} :
    U.classOf a = U.classOf b ↔ ∀ᶠ i in U, a i = b i :=
  RingCon.eq _
variable {U}
theorem Ultrafilter.Ultraproduct.classOf_comp_eq_iff {μ : Type*} [Finite μ] {y y' : μ → ∀ i, R i} :
    U.classOf ∘ y = U.classOf ∘ y' ↔ ∀ᶠ i in U, (y · i) = (y' · i) := by
  simp [funext_iff, classOf_eq_iff]
theorem Ultrafilter.Ultraproduct.classOf_eq_zero_iff {a : ∀ i, R i} : U.classOf a = 0 ↔ ∀ᶠ i in U, a i = 0 :=
  classOf_eq_iff (b := 0)
theorem Ultrafilter.Ultraproduct.classOf_ne_zero_iff {a : ∀ i, R i} : U.classOf a ≠ 0 ↔ ∀ᶠ i in U, a i ≠ 0 :=
  classOf_eq_zero_iff.not.trans eventually_not.symm
theorem Ultrafilter.Ultraproduct.isUnit_classOf {a : ∀ i, R i} (unit : ∀ᶠ i in U, IsUnit (a i)) : IsUnit (U.classOf a) :=
  have ⟨b, inverse⟩ := skolem.1 (unit.mono fun _ ↦ IsUnit.exists_right_inv)
  .of_mul_eq_one (U.classOf b) (classOf_eq_iff.2 inverse)
variable (U) {S : ι → Type*} [∀ i, CommRing (S i)]
def Ultrafilter.Ultraproduct.map (φ : ∀ i, R i →+* S i) : U.Product R →+* U.Product S :=
  (U.eventuallyEqCon R).lift (U.classOf.comp (RingHom.pi fun i ↦ (φ i).comp (Pi.evalRingHom R i)))
    fun _ _ h ↦ classOf_eq_iff.2 (h.mono fun i ↦ congrArg (φ i))
def Ultrafilter.Ultraproduct.mapAddHom (φ : ∀ i, R i →+ S i) : U.Product R →+ U.Product S :=
  (U.eventuallyEqCon R).toAddCon.lift (U.classOf.toAddMonoidHom.comp (.piMap φ))
    fun _ _ h ↦ classOf_eq_iff.2 (h.mono fun i ↦ congrArg (φ i))
variable [∀ i, Algebra (R i) (S i)]
instance : Algebra (U.Product R) (U.Product S) :=
  (map U fun i ↦ algebraMap (R i) (S i)).toAlgebra
variable {U}
@[simp]
theorem Ultrafilter.Ultraproduct.algebraMap_classOf (a : ∀ i, R i) : algebraMap (U.Product R) (U.Product S)
    (U.classOf a) = U.classOf fun i ↦ algebraMap (R i) (S i) (a i) := rfl
@[simp]
theorem Ultrafilter.Ultraproduct.classOf_smul (a : ∀ i, R i) (b : ∀ i, S i) :
    U.classOf a • U.classOf b = U.classOf fun i ↦ a i • b i := by
  simp only [Algebra.smul_def, algebraMap_classOf, ← map_mul, Pi.mul_def]
theorem Ultrafilter.Ultraproduct.aeval_map_classOf {σ : Type*} (P : MvPolynomial σ (∀ i, R i)) (x : σ → ∀ i, S i) :
    (P.map U.classOf).aeval (U.classOf <| x ·) =
      U.classOf fun i ↦ (P.map (Pi.evalRingHom R i)).aeval (x · i) := by
  induction P using MvPolynomial.induction_on <;> simp [← Pi.add_def, ← Pi.mul_def, *]
variable (U) in
def Ultrafilter.Ultraproduct.mapDerivation (D : ∀ i, Derivation (R i) (S i) (S i)) :
    Derivation (U.Product R) (U.Product S) (U.Product S) :=
  .mk' { mapAddHom U fun i ↦ (D i).toLinearMap.toAddMonoidHom with
      map_smul' := by
        rintro ⟨a⟩ ⟨b⟩
        exact congrArg U.classOf (funext fun i ↦ by simp) } <| by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg U.classOf (funext fun i ↦ (D i).leibniz ..)
end Ring
variable [∀ i, Field (R i)]
instance : Field (U.Product R) where
  inv := Quotient.map' (·⁻¹) fun _ _ h ↦ h.mono fun _ ↦ congrArg Inv.inv
  exists_pair_ne := ⟨U.classOf 1, 0, classOf_ne_zero_iff.2 (.of_forall fun _ ↦ one_ne_zero)⟩
  mul_inv_cancel x ne := by
    obtain ⟨a, rfl⟩ := classOf_surjective U x
    exact classOf_eq_iff.2 ((classOf_ne_zero_iff.1 ne).mono fun _ ↦ mul_inv_cancel₀)
  inv_zero := classOf_eq_iff.2 (.of_forall fun _ ↦ inv_zero)
  qsmul := _
  nnqsmul := _
variable {R} {S : ι → Type*} [∀ i, Field (S i)]
instance [∀ i, CharZero (R i)] : CharZero (U.Product R) :=
  charZero_of_injective_ringHom (U.classOf.comp (algebraMap ℚ (∀ i, R i))).injective
theorem Ultrafilter.Ultraproduct.isAlgClosed_of_eventually_exists_isRoot
    (h : ∀ d ≠ 0, ∀ᶠ i in U, ∀ q : Polynomial (R i), q.natDegree = d → ∃ x, q.IsRoot x) :
    IsAlgClosed (U.Product R) := by
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, degree_eq, q_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective U.classOf (classOf_surjective U) p) monic
  obtain ⟨a, ha⟩ := skolem.1 <| (h _ irreducible.natDegree_pos.ne').mono fun i root ↦
    root (q.map (Pi.evalRingHom R i)) ((q_monic.natDegree_map _).trans degree_eq)
  refine ⟨U.classOf a, ?_⟩
  rw [Polynomial.eval_map_apply, classOf_eq_zero_iff]
  exact ha.mono fun i ↦ (Polynomial.eval_map_apply (Pi.evalRingHom R i) a).symm.trans
instance [∀ i, IsAlgClosed (R i)] : IsAlgClosed (U.Product R) :=
  isAlgClosed_of_eventually_exists_isRoot U fun _ ne ↦ .of_forall fun _ q eq ↦
    IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne (eq.trans_ne ne))
variable {U}
theorem Ultrafilter.Ultraproduct.exists_classOf_comp_eq {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] (Ψ : A →+* U.Product fun _ ↦ k) :
    ∃ ρ : ι → A →+* k, U.classOf.comp (.pi ρ) = Ψ := by
  obtain ⟨n, π, onto, S, hS⟩ := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  choose x hx using fun s ↦ classOf_surjective U (Ψ (π (.X s)))
  have value (p : MvPolynomial (Fin n) ℚ) : U.classOf (p.aeval x) = Ψ (π p) := by
    induction p using MvPolynomial.induction_on <;> simp [*, RingHom.map_rat_algebraMap]
  have relations : ∀ᶠ i in U, ∀ p ∈ S, p.aeval x i = 0 := S.eventually_all.2 fun p hp ↦
    have zero : π p = 0 := hS.le (Ideal.subset_span hp)
    classOf_eq_zero_iff.1 (by simp [value, zero])
  let φ (i) := (Pi.evalRingHom _ i).comp (MvPolynomial.aeval (R := ℚ) x).toRingHom
  have terms : ∀ᶠ i in U, ∃ ρ : A →+* k, ∀ p, ρ (π p) = φ i p := relations.mono fun i zero ↦
    ⟨_, π.toRingHom.liftOfSurjective_comp_apply onto ⟨φ i, hS ▸ Ideal.span_le.2 zero⟩⟩
  obtain ⟨ρ, hρ⟩ := terms.choice
  exact ⟨ρ, RingHom.ext <| onto.forall.2 fun p ↦
    (classOf_eq_iff.2 (hρ.mono fun i eq ↦ eq p)).trans (value p)⟩
variable [∀ i, Algebra (R i) (S i)]
theorem Ultrafilter.Ultraproduct.classOf_inv (a : ∀ i, R i) : U.classOf a⁻¹ = (U.classOf a)⁻¹ := rfl
theorem Ultrafilter.Ultraproduct.algebraicIndependent_classOf {σ : Type*} {x : σ → ∀ i, S i}
    (hx : ∀ᶠ i in U, AlgebraicIndependent (R i) (x · i)) :
    AlgebraicIndependent (U.Product R) fun s ↦ U.classOf (x s) := by
  refine algebraicIndependent_iff.2 fun P relation ↦ ?_
  obtain ⟨P, rfl⟩ := P.map_surjective _ (classOf_surjective U)
  rw [aeval_map_classOf, classOf_eq_zero_iff] at relation
  refine MvPolynomial.ext _ _ fun m ↦ classOf_eq_zero_iff.2 ?_
  filter_upwards [hx, relation] with i independent zero
  exact (have eqStep1 := independent.eq_zero_of_aeval_eq_zero _ zero; congr(($eqStep1).coeff m))
end
end
end
end

-- Lib.Field.LinearDisjointness.BaseChange
section
open IntermediateField Set
namespace FunctionField
variable {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L] [Algebra k K] [Algebra k L]
  [Algebra F L] {j : K →ₐ[k] L} {z : σ → K}
variable (F j) in
abbrev IsFieldBaseChange : Prop := IsFibrePower F fun _ : Unit ↦ j
theorem IsFieldBaseChange.adjoin_range (h : IsFieldBaseChange F j) : adjoin F (range j) = ⊤ := by
  simpa [iUnion_const] using h.adjoin_eq_top
variable [Algebra k F] [IsScalarTower k F L]
namespace IsFieldBaseChange
theorem of_trdeg_le [FinTrdeg k K] (gen : adjoin F (range j) = ⊤)
    (le : Algebra.trdeg k K ≤ Algebra.trdeg F L) : IsFieldBaseChange F j := by
  obtain ⟨z, hz⟩ := exists_finset_isTranscendenceBasis k K
  have top : adjoin F (⋃ _ : Unit, range j) = ⊤ := by rwa [iUnion_const]
  have algebraic : Algebra.IsAlgebraic (Algebra.adjoin F (range fun p : Unit × z ↦ j p.2)) L :=
    ⟨fun _ ↦ isAlgebraic_of_mem_adjoin_iUnion (ι := fun _ ↦ j) hz (top.ge mem_top)⟩
  have basis : IsTranscendenceBasis F fun p : Unit × z ↦ j p.2 :=
    algebraic.isTranscendenceBasis_of_le_trdeg_of_finite F _
      (by simpa using hz.cardinalMk_eq_trdeg.trans_le le)
  exact ⟨top, .of_isTranscendenceBasis hz basis.1⟩
theorem of_isAlgebraic [Algebra.IsAlgebraic k F] (gen : adjoin F (range j) = ⊤) :
    IsFieldBaseChange F j where
  adjoin_eq_top := by simpa [iUnion_const]
  isFreeFamily _ _ hz := ((hz.1.map' j.injective).extendScalars F).comp _ Prod.snd_injective
variable (h : IsFieldBaseChange F j)
include h
theorem isTranscendenceBasis (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (IsFibrePower.isTranscendenceBasis h hz).comp_equiv (Equiv.punitProd σ).symm
theorem trdeg_eq : Algebra.trdeg F L = Algebra.trdeg k K :=
  have ⟨_, hz⟩ := exists_isTranscendenceBasis k K
  (h.isTranscendenceBasis hz).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg
theorem isDisjointCompositum [CharZero k] [IsIntegrallyClosedIn k K] :
    Field.IsDisjointCompositum (algebraMap k F) (j : K →+* L) :=
  .of_linearDisjoint (h.isFreeFamily.linearDisjoint_fieldRange ()) h.adjoin_range
end IsFieldBaseChange
variable (k K F) in
theorem exists_isFieldBaseChange [fg : Algebra.EssFiniteType k K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
      (j : K →ₐ[k] L), IsFieldBaseChange F j :=
  have ⟨_, free⟩ := exists_isFreeFamily F Unit fg
  have ⟨ι, h, _⟩ := free.exists_isFibrePower
  ⟨_, _, _, _, inferInstance, ι (), h⟩
end FunctionField
end

-- Lib.Field.Transcendence.RelationDegree
section
open MvPolynomial Set IntermediateField
namespace AlgebraicIndependent
variable {k L ι τ : Type*} [Field k] [Field L] [Algebra k L]
open algebraAdjoinAdjoin in
theorem natDegree_minpoly_eq_degreeOf {x : ι → L} {e : Option τ ≃ ι}
    (hz : AlgebraicIndependent k (x ∘ e ∘ some)) {F : MvPolynomial ι k} (hF : Irreducible F)
    (root : aeval x F = 0) :
    (minpoly (adjoin k (range (x ∘ e ∘ some))) (x (e none))).natDegree = F.degreeOf (e none) := by
  let P := optionEquivLeft k τ (rename e.symm F)
  have hP : Irreducible P := (hF.map (renameEquiv k e.symm)).map _
  rw [← eval₂_optionEquivLeft_rename e] at root
  let R := MvPolynomial τ k
  let E := adjoin k (range (x ∘ e ∘ some))
  let φ := hz.aevalEquiv.toRingEquiv
  algebraize [(algebraMap _ E).comp φ.toRingHom, (aeval (R := k) (x ∘ e ∘ some)).toRingHom]
  have : IsScalarTower R E L := .of_algebraMap_eq fun p ↦ (hz.algebraMap_aevalEquiv p).symm
  have : IsFractionRing R E := .of_ringEquiv_left φ fun _ ↦ rfl
  have primitive : P.IsPrimitive :=
    hP.isPrimitive (P.natDegree_pos_of_eval₂_root hP.ne_zero _ root hz.eq_zero_of_aeval_eq_zero).ne'
  have irreducible : Irreducible (P.map (algebraMap R E)) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hP
  rw [← minpoly.eq_of_irreducible irreducible
    (by simpa), Polynomial.natDegree_mul_leadingCoeff_inv _
    irreducible.ne_zero, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R E),
    natDegree_optionEquivLeft, ← degreeOf_rename_of_injective e.symm.injective, e.symm_apply_apply]
end AlgebraicIndependent
end

-- Lib.Birational.LinearSys
section
section
namespace FunctionField
end FunctionField
open FunctionField
open IntermediateField Pointwise Set Submodule
variable {k K F L : Type*} [Field k] [Field K] [Field F] [Field L] [Algebra k K] {U V : Set K}
variable (k) in
noncomputable abbrev FunctionField.fieldOfRatios (U : Set K) : IntermediateField k K := adjoin k (U / U)
variable (k) in
def FunctionField.IsBirationalSystem (U : Set K) : Prop := fieldOfRatios k U = ⊤
theorem FunctionField.div_mem_fieldOfRatios {f g : K} (hf : f ∈ U) (hg : g ∈ U) : f / g ∈ fieldOfRatios k U :=
  subset_adjoin k _ (div_mem_div hf hg)
theorem FunctionField.fieldOfRatios_le {E : IntermediateField k K} (h : ∀ f ∈ U, ∀ g ∈ U, f / g ∈ E) :
    fieldOfRatios k U ≤ E :=
  adjoin_le_iff.2 (div_subset_iff.2 h)
theorem FunctionField.fieldOfRatios_le_of_div_mem {E : IntermediateField k K} {c : K} (hc : c ≠ 0)
    (h : ∀ f ∈ U, f / c ∈ E) : fieldOfRatios k U ≤ E :=
  fieldOfRatios_le fun f hf g hg ↦ div_div_div_cancel_right₀ hc f g ▸ div_mem (h f hf) (h g hg)
theorem FunctionField.fieldOfRatios_mono (h : U ⊆ V) : fieldOfRatios k U ≤ fieldOfRatios k V :=
  fieldOfRatios_le fun _ hf _ hg ↦ div_mem_fieldOfRatios (h hf) (h hg)
theorem FunctionField.fieldOfRatios_le_of_mul_mem {c : K} (hc : c ≠ 0) (h : ∀ f ∈ U, f * c ∈ V) :
    fieldOfRatios k U ≤ fieldOfRatios k V :=
  fieldOfRatios_le fun f hf g hg ↦
    mul_div_mul_right f g hc ▸ div_mem_fieldOfRatios (h f hf) (h g hg)
theorem FunctionField.adjoin_le_fieldOfRatios {g : K} (hg : g ≠ 0) (mem : ∀ a ∈ insert 1 V, g * a ∈ U) :
    adjoin k V ≤ fieldOfRatios k U := adjoin_le_iff.2 fun a ha ↦ by
  simpa [hg] using div_mem_fieldOfRatios (k := k) (mem a (.inr ha)) (mem 1 (.inl rfl))
theorem FunctionField.fieldOfRatios_le_adjoin {g : K} (hg : g ≠ 0) :
    fieldOfRatios k U ≤ adjoin k {a | g * a ∈ U} :=
  fieldOfRatios_le_of_div_mem hg fun f hf ↦ subset_adjoin k _ (by simpa [mul_div_cancel₀, hg])
theorem IsTranscendenceBasis.exists_forall_mul_mem {σ : Type*} {z : σ → K}
    (hz : IsTranscendenceBasis k z) {g : K} (ne : g ≠ 0)
    (algebraic : Algebra.IsAlgebraic (fieldOfRatios k U) K) :
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∀ i, g * y i ∈ U :=
  have : Algebra.IsAlgebraic (adjoin k {a | g * a ∈ U}) K :=
    isAlgebraic_of_le (fieldOfRatios_le_adjoin ne)
  hz.exists_forall_mem {a | g * a ∈ U}
theorem FunctionField.div_mem_fieldOfRatios_of_mem_span {R : Type*} [CommRing R] [Algebra R K]
    (le : ∀ c, algebraMap R K c ∈ fieldOfRatios k U) {f g : K} (hf : f ∈ span R U)
    (hg : g ∈ span R U) : f / g ∈ fieldOfRatios k U := by
  have linear {d g : K} (h : ∀ u ∈ U, u / d ∈ fieldOfRatios k U) (hg : g ∈ span R U) :
      g / d ∈ fieldOfRatios k U := by
    induction hg using span_induction <;>
      simp [add_div, Algebra.smul_def, mul_div_assoc, add_mem, mul_mem, *]
  refine linear (fun u hu ↦ ?_) hf
  simpa using inv_mem (linear (fun u' hu' ↦ div_mem_fieldOfRatios hu' hu) hg)
theorem FunctionField.fieldOfRatios_span : fieldOfRatios k (span k U : Set K) = fieldOfRatios k U :=
  (fieldOfRatios_mono subset_span).antisymm' <| fieldOfRatios_le fun _ hf _ ↦
    div_mem_fieldOfRatios_of_mem_span (fieldOfRatios k U).algebraMap_mem hf
theorem FunctionField.IsBirationalSystem.of_subset_span (h : IsBirationalSystem k U) (subset : U ⊆ span k V) :
    IsBirationalSystem k V :=
  eq_top_mono ((fieldOfRatios_mono subset).trans fieldOfRatios_span.le) h
theorem FunctionField.IsBirationalSystem.of_span_eq_top {E : IntermediateField k K} (le : E ≤ fieldOfRatios k U)
    (spans : span E U = ⊤) : IsBirationalSystem k U :=
  eq_top_iff.2 fun y _ ↦
    div_one y ▸ div_mem_fieldOfRatios_of_mem_span (le ·.2) (spans.ge trivial) (spans.ge trivial)
theorem FunctionField.IsBirationalSystem.adjoin_eq_top (h : IsBirationalSystem k U) : adjoin k U = ⊤ :=
  eq_top_mono (fieldOfRatios_le fun _ hf _ hg ↦
    div_mem (subset_adjoin k U hf) (subset_adjoin k U hg)) h
theorem FunctionField.IsBirationalSystem.of_one_mem (one : 1 ∈ U) (top : adjoin k U = ⊤) :
    IsBirationalSystem k U :=
  eq_top_mono (adjoin_le_fieldOfRatios one_ne_zero (by simpa using one)) top
theorem FunctionField.IsBirationalSystem.adjoin_div_eq_top {ι : Type*} {ψ : ι → K} {b : ι}
    (h : IsBirationalSystem k (range ψ)) (hb : ψ b ≠ 0) : adjoin k (range (ψ · / ψ b)) = ⊤ :=
  eq_top_mono (fieldOfRatios_le_of_div_mem hb <|
    forall_mem_range.2 fun a ↦ subset_adjoin k _ ⟨a, rfl⟩) h
theorem FunctionField.fieldOfRatios_image [Algebra k L] [Algebra F L] [Algebra k F] [IsScalarTower k F L]
    (j : K →ₐ[k] L) : fieldOfRatios F (j '' U) = adjoin F (j '' fieldOfRatios k U) := by
  have ratios : j '' (U / U) = j '' U / j '' U := image_image2_distrib (map_div₀ j)
  rw [adjoin_image_adjoin, ratios]
end
end

-- Lib.CommAlg.Affine.GenericPoint
section
open MvPolynomial Set
universe u v
variable {k : Type u} {ι : Type v} {L : Type*} [Field k] [Field L] [Algebra k L]
open IntermediateField in
theorem Ideal.exists_ker_aeval_eq (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K) (w : ι → K),
      adjoin k (range w) = ⊤ ∧ RingHom.ker (aeval w) = q := by
  let π := IsScalarTower.toAlgHom k (MvPolynomial ι k) q.ResidueField
  let K := adjoin k (range (π ∘ X))
  have ker_eq : RingHom.ker (aeval (π ∘ X)) = q := aeval_unique π ▸ q.ker_algebraMap_residueField
  exact ⟨K, _, _, _, adjoin_range_coord_eq_top k (π ∘ X),
    (ker_aeval_comp _ K.val K.val.injective).symm.trans ker_eq⟩
theorem AlgebraicIndependent.exists_ker_aeval_eq [Finite ι] [IsAlgClosed L] {t : ι → L}
    (ht : AlgebraicIndependent k t) (J : Ideal (MvPolynomial ι k)) [J.IsPrime] :
    ∃ z : ι → L, RingHom.ker (aeval z) = J ∧
      ∃ T : Finset ι, EqOn z t T ∧ pointDim k z ≤ T.card := by
  obtain ⟨K, _, _, w, top, rfl⟩ := J.exists_ker_aeval_eq
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k w
  lift T to Finset ι using T.toFinite
  obtain ⟨φ, hφ⟩ := basis.exists_algHom_comp_eq (ht.comp ((↑) : T → ι) Subtype.val_injective)
  have dim : pointDim k w ≤ T.card := by
    grw [pointDim_le_of_isAlgebraic (basis.isAlgebraic_field.1 <| w ·), pointDim_le_fintypeCard]
    simp
  exact ⟨φ ∘ w, ker_aeval_comp w φ φ.injective, T, Subtype.forall.1 (congrFun hφ),
    (SpecializesOver.algHom_comp w φ).pointDim_le.trans dim⟩
theorem MvPolynomial.exists_ker_mem_minimalPrimes [Finite ι] {I : Ideal (MvPolynomial ι k)}
    {y : ι → L} (zero : I ≤ RingHom.ker (aeval y)) :
    ∃ w : ι → AlgebraicClosure (FractionRing (MvPolynomial ι k)),
      RingHom.ker (aeval w) ∈ I.minimalPrimes ∧ SpecializesOver k w y := by
  have := RingHom.ker_isPrime (aeval (R := k) y)
  obtain ⟨q, minimal, le : q ≤ RingHom.ker (aeval y)⟩ := Ideal.exists_minimalPrimes_le zero
  have := minimal.isPrime
  obtain ⟨w, rfl, -⟩ := (algebraicIndependent_X_algebraicClosure ι k).exists_ker_aeval_eq q
  exact ⟨w, minimal, le⟩
variable [Fintype ι] {Ω : Type*} [Field Ω] [Algebra k Ω] {w : ι → Ω} {u : ι → L}
  {f : MvPolynomial ι k}
theorem krull_principal_ideal
    (minimal : RingHom.ker (aeval u) ∈ (RingHom.ker (aeval w) ⊔ .span {f}).minimalPrimes) :
    pointDim k w ≤ pointDim k u + 1 := by
  obtain ⟨T, card_eq, -, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := k) u
  simp only [IntermediateField.isAlgebraic_adjoin_iff] at algebraic
  let φ := aeval (R := k) w
  let g (o : Option T) := o.elim f (X ·)
  let E := IntermediateField.adjoin k (range (φ ∘ g))
  let B := E.toSubalgebra.comap φ
  have mem (o) : g o ∈ B := IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  have special : RingHom.ker φ ≤ RingHom.ker (aeval u) := le_sup_left.trans minimal.le
  have equations : ↑(RingHom.ker φ) ∪ {f} ⊆ (B : Set _) :=
    union_subset (fun P (root : φ P = 0) ↦ by simp [B, root]) (singleton_subset_iff.2 (mem none))
  rw [← (RingHom.ker (aeval w)).span_eq, ← Ideal.span_union] at minimal
  have values : Algebra.adjoin k (range fun i : T ↦ u i) ≤ B.map (aeval u) :=
    Algebra.adjoin_le (forall_mem_range.2 fun i ↦ ⟨_, mem i, aeval_X ..⟩)
  have over_E (i) : IsAlgebraic E (w i) := by
    obtain ⟨r, notMem, integral : IsIntegral B r, cleared : IsIntegral B (r * X i)⟩ :=
      Ideal.exists_isIntegral_mul_of_mem_minimalPrimes (finite_range X) adjoin_range_X B minimal
        equations (χ := (aeval u).toRingHom) rfl
        (by simpa using! (algebraic · |>.tower_top_of_subalgebra_le values)) _
    have ne : φ r ≠ 0 := mt (@special r) notMem
    have product : IsIntegral E (φ r * w i) := by simpa [φ] using! cleared.map_of_comap
    exact .of_mul (by simpa) integral.map_of_comap.isAlgebraic product.isAlgebraic
  calc pointDim k w ≤ Fintype.card (Option T) :=
        (pointDim_le_of_isAlgebraic over_E).trans (pointDim_le_fintypeCard _)
    _ = pointDim k u + 1 := by simp [card_eq]
variable {A : Type*} [CommRing A] in
def Ideal.iteratedSection : List A → Ideal A
  | [] => ⊥
  | f :: l => (⨆ n : ℕ, (iteratedSection l).colon {f ^ n}) ⊔ span {f}
theorem MvPolynomial.exists_mem_zeroLocus_iteratedSection {F : Set (MvPolynomial ι k)}
    (minimal : RingHom.ker (aeval u) ∈ (Ideal.span F).minimalPrimes) {c : ℕ}
    (le : pointDim k u + c ≤ Fintype.card ι) :
    ∃ l : List F, l.length = c ∧ u ∈ zeroLocus L (.iteratedSection (l.map Subtype.val)) := by
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ι k))
  suffices ∃ l : List F, l.length = c ∧ ∃ z : ι → Ω, SpecializesOver k z u ∧
      Fintype.card ι ≤ pointDim k z + c ∧
        .iteratedSection (l.map Subtype.val) ≤ RingHom.ker (aeval (R := k) z) from
    this.imp fun l ⟨length, z, above, _, cut⟩ ↦ ⟨length, fun _ mem ↦ above _ (cut mem)⟩
  induction c with
  | zero =>
    have free := algebraicIndependent_X_algebraicClosure ι k
    exact ⟨[], rfl, _, free.specializesOver u, free.pointDim_eq_card.ge, bot_le⟩
  | succ c ih =>
  obtain ⟨l, rfl, z, above, dim, cut⟩ := ih (by omega)
  have prime := RingHom.ker_isPrime (aeval (R := k) z)
  obtain ⟨f, hf, ne⟩ : ∃ f ∈ F, aeval z f ≠ 0 := by
    by_contra! solves
    have back : SpecializesOver k u z :=
      minimal.2 ⟨prime, Ideal.span_le.2 solves⟩ above
    have smaller : pointDim k z ≤ pointDim k u := back.pointDim_le
    omega
  let J := Ideal.iteratedSection (l.map Subtype.val)
  have remains (n : ℕ) : J.colon {f ^ n} ≤ RingHom.ker (aeval z) := fun a mem ↦
    have product : a * f ^ n ∈ J := Submodule.mem_colon_singleton.1 mem
    (prime.mem_or_mem (cut product)).resolve_right (mt (prime.mem_of_pow_mem n) ne)
  have zero : RingHom.ker (aeval z) ⊔ .span {f} ≤ RingHom.ker (aeval u) :=
    sup_le above (minimal.le.trans' (Ideal.span_mono (by simpa)))
  obtain ⟨v, component, from_v⟩ := exists_ker_mem_minimalPrimes zero
  have drop : pointDim k z ≤ pointDim k v + 1 := krull_principal_ideal component
  exact ⟨⟨f, hf⟩ :: l, rfl, v, from_v, by omega,
    (sup_le_sup_right (iSup_le remains) _).trans component.le⟩
end

-- Lib.CommAlg.Affine.JacobianCriterion
section
open MvPolynomial
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}
section Relations
variable [IsDomain R] {P : MvPolynomial ι R}
theorem MvPolynomial.pderiv_ne_zero_of_mem_support {m : ι →₀ ℕ} (hm : m ∈ P.support) {i : ι}
    (ne : (m i : R) ≠ 0) : pderiv i P ≠ 0 := by
  have pos : m i ≠ 0 := fun zero ↦ by simp [zero] at ne
  obtain ⟨m, rfl⟩ : ∃ n, n + .single i 1 = m := ⟨_, m.sub_add_single_one_cancel pos⟩
  have term : P.coeff (m + .single i 1) * (m i + 1) ≠ 0 :=
    mul_ne_zero (mem_support_iff.1 hm) (by simpa using ne)
  exact ne_zero_iff.2 ⟨m, by rwa [coeff_pderiv]⟩
variable [CharZero R]
theorem MvPolynomial.eq_C_of_pderiv_eq_zero (closed : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.1 <| (totalDegree_eq_zero_iff _ P).2 fun _ hm i ↦
    by_contra fun ne ↦ pderiv_ne_zero_of_mem_support hm (Nat.cast_ne_zero.2 ne) (closed i)
theorem MvPolynomial.eq_zero_of_pderiv_stable {S : MvPolynomial ι R → Prop}
    (stable : ∀ i P, S P → S (pderiv i P)) (constant : ∀ c, S (C c) → c = 0) (hP : S P) :
    P = 0 := by
  induction degree : P.totalDegree using Nat.strong_induction_on generalizing P with | _ n ih
  subst degree
  have closed (i) : pderiv i P = 0 :=
    by_contra fun ne ↦ ne (ih _ (totalDegree_pderiv_lt ne) (stable i P hP) rfl)
  rw [eq_C_of_pderiv_eq_zero closed] at hP ⊢
  simp [constant _ hP]
variable [FaithfulSMul R A]
theorem AlgebraicIndependent.of_aeval_pderiv_eq_zero
    (stable : ∀ i (P : MvPolynomial ι R), aeval x P = 0 → aeval x (pderiv i P) = 0) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun _ root ↦ eq_zero_of_pderiv_stable stable (by simp) root
end Relations
section Perfect
variable {k : Type*} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime]
theorem LinearIndependent.pow_char [IsDomain A] [Algebra k A] [CharP A p]
    (h : LinearIndependent k x) : LinearIndependent k (x · ^ p) :=
  have : CharP k p := (algebraMap k A).charP (algebraMap k A).injective p
  h.map_of_surjective_injectiveₛ (frobenius k p) (frobenius A p : A →+ A)
    (surjective_frobenius k p) (frobenius_inj A p) (by simp [frobenius_def, smul_pow])
theorem algebraicIndependent_of_aeval_pderiv_eq_zero {L : Type*} [Field L] [Algebra k L] [CharP k p]
    {x : ι → L} (stable : ∀ i (P : MvPolynomial ι k), aeval x P = 0 → aeval x (pderiv i P) = 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  by_contra! dependent
  obtain ⟨P, least⟩ := exists_minimalFor_of_wellFoundedLT _ totalDegree dependent
  obtain ⟨root, ne⟩ := least.prop
  have le (Q) (ne : Q ≠ 0) (root : aeval x Q = 0) : P.totalDegree ≤ Q.totalDegree :=
    least.le ⟨root, ne⟩
  have := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨i, m, hm, not_dvd⟩ : ∃ i, ∃ m ∈ P.support, ¬ p ∣ m i :=
    exists_mem_support_not_dvd_of_forall_totalDegree_le p Fact.out (fun _ h ↦ h.pow_char) le ne root
  have pderiv_ne : pderiv i P ≠ 0 :=
    pderiv_ne_zero_of_mem_support hm ((CharP.cast_eq_zero_iff k p _).not.2 not_dvd)
  exact (totalDegree_pderiv_lt pderiv_ne).not_ge (le _ pderiv_ne (stable i P root))
end Perfect
namespace Derivation
variable [IsDomain A] [Fintype ι] [DecidableEq ι] (D : ι → Derivation R A A)
theorem algebraicIndependent_of_det_ne_zero [IsDomain R] [CharZero R] [FaithfulSMul R A]
    (ne : (jacobian D x).det ≠ 0) : AlgebraicIndependent R x := by
  refine .of_aeval_pderiv_eq_zero fun i P root ↦ ?_
  have chain_rule : Matrix.vecMul (fun i ↦ aeval x (pderiv i P)) (jacobian D x) = 0 := by
    ext j
    simpa [root, Matrix.vecMul, dotProduct] using ((D j).map_aeval_eq_sum_pderiv x P).symm
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero ne chain_rule) i
variable {D} in
theorem linearIndependent_monomial (p : ℕ) [CharP A p] (S : Subring A)
    (constant : ∀ i (c : S), D i c = 0) (dual : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent S fun α : ι → Fin p ↦ ∏ i, x i ^ (α i : ℕ) := by
  let E (i) : Module.End S A := (x i • (D i).extendScalars S (constant i)).toLinearMap
  have euler (i) (P : MvPolynomial ι R) : E i (aeval x P) = aeval x (X i * pderiv i P) := by
    simp [E, extendScalars, (D i).map_aeval_eq_sum_pderiv, dual]
  have eigen (α : ι → Fin p) (i) : ∏ j, x j ^ (α j : ℕ) ∈ (E i).eigenspace (α i : ℕ) := by
    have value := euler i (monomial (Finsupp.equivFunOnFinite.symm (α ·)) 1)
    rw [X_mul_pderiv_monomial] at value
    simpa [aeval_monomial, Subring.smul_def] using value
  have distinct : Function.Injective fun a : Fin p ↦ ((a : ℕ) : S) :=
    fun a b eq ↦ Fin.ext (CharP.natCast_injOn_Iio S p a.2 b.2 eq)
  have independent : iSupIndep fun α : ι → Fin p ↦ ⨅ i, (E i).eigenspace (α i : ℕ) :=
    .iInf _ fun i ↦ (E i).eigenspaces_iSupIndep.comp distinct
  have ne (i) : x i ≠ 0 := fun zero ↦ by simpa [zero] using dual i i
  exact independent.linearIndependent _ (by simp [eigen]) (by simp [Finset.prod_ne_zero_iff, ne])
end Derivation
end

-- Lib.LinearAlgebra.Nilpotent.Basic
section
namespace Matrix
open Polynomial
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {f : Matrix ι ι K}
theorem isNilpotent_of_trace_mul_eq_zero (zero : ∀ g ∈ Algebra.adjoin K {f}, (f * g).trace = 0) :
    IsNilpotent f := by
  let A := Algebra.adjoin K {f}
  let x : A := ⟨f, Algebra.self_mem_adjoin_singleton K f⟩
  have : IsArtinianRing A := .of_finite K A
  obtain ⟨k, stationary⟩ := IsArtinian.range_smul_pow_stabilizes A x
  obtain ⟨y, fixes⟩ : ∃ y, x ^ k * (x ^ (k + 1) * y) = x ^ k := by
    simpa [-Subtype.exists, ← mul_assoc, ← pow_add] using
      (stationary (k + (k + 1)) le_self_add).le ⟨1, rfl⟩
  let e := x ^ (k + 1) * y
  have idempotent : IsIdempotentElem e := show e * e = e by linear_combination x * y * fixes
  have trace_eq : e.1.trace = 0 := by simpa [e, pow_succ', mul_assoc] using zero _ (x ^ k * y).2
  have vanishes : e.1 = 0 := toLinAlgEquiv'.map_eq_zero_iff.1 <|
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      ((idempotent.map A.val).map toLinAlgEquiv') ((trace_toLin'_eq _).trans trace_eq)
  have power : f ^ k * e.1 = f ^ k := congr(($fixes).1)
  exact ⟨k, by rw [← power, vanishes, mul_zero]⟩
variable {R : Type*} [CommRing R] [NoZeroDivisors R] {M : Matrix ι ι R}
theorem charpoly_eq_X_pow_of_isNilpotent (hM : IsNilpotent M) :
    M.charpoly = X ^ Fintype.card ι :=
  sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
theorem det_one_add_of_isNilpotent (hM : IsNilpotent M) : (1 + M).det = 1 := by
  simpa [eval_charpoly] using (have eqStep1 := charpoly_eq_X_pow_of_isNilpotent hM.neg; congr(eval 1 ($eqStep1)))
theorem pow_eq_zero_of_isNilpotent_of_card_le (hM : IsNilpotent M) {k : ℕ}
    (le : Fintype.card ι ≤ k) :
    M ^ k = 0 :=
  pow_eq_zero_of_le le (by simpa [charpoly_eq_X_pow_of_isNilpotent hM] using M.aeval_self_charpoly)
end Matrix
end

-- Lib.LinearAlgebra.Spectrum.Semisimple
section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem Module.End.IsSemisimple.apply_eq_zero_of_apply_apply {f : Module.End K V}
    (hf : f.IsSemisimple) {v : V} (zero : f (f v) = 0) : f v = 0 := by
  have mem : v ∈ f.genEigenspace 0 (2 : ℕ) := mem_genEigenspace_nat.2 (by simpa [sq])
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by simp)] at mem
  simpa using mem
theorem Module.End.IsSemisimple.of_injective [FiniteDimensional K W] {f : End K V} {g : End K W}
    {T : V →ₗ[K] W} (injective : Function.Injective T) (eq : ∀ v, T (f v) = g (T v))
    (hg : g.IsSemisimple) : f.IsSemisimple :=
  isSemisimple_of_squarefree_aeval_eq_zero hg.minpoly_squarefree <|
    LinearMap.ext fun v ↦ injective (by simp [apply_aeval eq])
theorem Matrix.isSemisimple_of_mul_eq_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι K}
    {N : Matrix κ κ K} {φ : Matrix ι κ K} (injective : Function.Injective φ.mulVec)
    (eq : M * φ = φ * N) (semisimple : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple N.mulVecLin :=
  .of_injective (T := φ.mulVecLin) injective (by simp [eq]) semisimple
end

-- Lib.LinearAlgebra.Spectrum.Real
section
open scoped MatrixOrder
namespace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q T : Matrix ι ι ℝ} {v : ι → ℝ}
omit [DecidableEq ι] in
theorem PosDef.eq_zero_of_dotProduct_mulVec_self_eq_zero (hQ : Q.PosDef) (zero : v ⬝ᵥ Q *ᵥ v = 0) :
    v = 0 := by
  by_contra ne
  exact (hQ.dotProduct_mulVec_pos ne).ne' zero
namespace PosDef
variable (hQ : Q.PosDef) (selfAdjoint : Tᵀ * Q = Q * T)
include hQ selfAdjoint
theorem exists_isHermitian_conj :
    ∃ R : GL ι ℝ, Q = R.1ᵀ * R.1 ∧ (R.1 * T * R⁻¹.1).IsHermitian := by
  obtain ⟨_, ⟨R, rfl⟩, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  refine ⟨R, rfl, ?_⟩
  simpa [IsSymm, star_eq_conjTranspose, mul_assoc, transpose_nonsing_inv] using
    congr(R⁻¹.1ᵀ * $selfAdjoint * R⁻¹.1)
theorem isDiagonalizable : T.IsDiagonalizable := by
  obtain ⟨R, -, hF⟩ := hQ.exists_isHermitian_conj selfAdjoint
  convert isDiagonalizable_conjDiagonal (R⁻¹ * Unitary.toUnits hF.eigenvectorUnitary) hF.eigenvalues
  simpa [conjDiagonal_apply, mul_assoc, Function.comp_def, -coe_units_inv] using
    congr(R⁻¹.1 * $hF.spectral_theorem * R.1)
theorem form_le_of_spectrum_le {C : ℝ} (le : ∀ a ∈ spectrum ℝ T, a ≤ C) (v : ι → ℝ) :
    v ⬝ᵥ (Q * T) *ᵥ v ≤ C * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, rfl, hF⟩ := hQ.exists_isHermitian_conj selfAdjoint
  simpa [dotProduct_mulVec, vecMul_mulVec, mul_assoc, -coe_units_inv] using
    hF.dotProduct_mulVec_le_of_spectrum_le (by rwa [spectrum.units_conjugate]) (R.1 *ᵥ v)
end PosDef
end Matrix
end

-- Lib.LinearAlgebra.BaseChange.ComplexDescent
section
namespace Submodule
theorem exists_complexSpan_eq {ι : Type*} [Finite ι] {V : Submodule ℂ (ι → ℂ)}
    (stable : ∀ φ : ℂ ≃+* ℂ, ∀ z ∈ V, φ ∘ z ∈ V) :
    ∃ U : Submodule ℚ (ι → ℚ), U.complexSpan = V := by
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft ι),
    le_antisymm (piBaseChange_le.2 fun _ ↦ id) ?_⟩
  exact le_of_stable_of_forall_algebraMap_comp_mem (fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ (σ : ℂ →+ ℂ))
    (fun _ fixed ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (by simpa using fixed))
    (stable ·.toRingEquiv) fun q hq ↦ subset_span ⟨q, hq, rfl⟩
end Submodule
end

-- Lib.LinearAlgebra.Small.EntryBound
section
theorem norm_sum_smul_le_card_mul {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C)
    (t : ι → 𝕜) : ‖∑ j, t j • v j‖ ≤ Fintype.card ι * C * ‖t‖ :=
  calc ‖∑ j, t j • v j‖ ≤ ∑ _j : ι, C * ‖t‖ := norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, norm_le_pi_norm t j, hv j, mul_comm]
    _ = Fintype.card ι * C * ‖t‖ := by simp [mul_assoc]
namespace Matrix
variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}
variable [Fintype ι] [Fintype κ]
theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)
theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))
open scoped Matrix.Norms.Operator in
theorem linfty_opNorm_le_card_mul {A : Matrix ι κ R} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card κ * C := by
  lift C to NNReal using hC
  rw [linfty_opNorm_def]
  norm_cast
  exact Finset.sup_le fun i _ => by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖A i j‖₊) C fun j _ => hA i j
open scoped Matrix.Norms.Operator in
theorem linfty_opNorm_one_le [NormOneClass R] [DecidableEq ι] : ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  grw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_const_le, norm_one]
theorem dotProduct_mulVec_self_le {A : Matrix ι ι ℝ} {v : ι → ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hv : ∀ i, |v i| ≤ a) : v ⬝ᵥ A *ᵥ v ≤ (Fintype.card ι * a) ^ 2 * C := by
  have row_le (i) := abs_dotProduct_le_card_mul (hA i) hv
  exact (le_of_abs_le (abs_dotProduct_le_card_mul hv row_le)).trans_eq (by ring)
end Matrix
end

-- Lib.LinearAlgebra.Determinant.MaximalMinors
section
open Matrix
variable {m n R S F K : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S] [FunLike F R S]
  [RingHomClass F R S] (φ : F) [Field K]
namespace Matrix
theorem maximalMinor_map (A : Matrix m n R) : (A.map φ).maximalMinor = φ ∘ A.maximalMinor :=
  funext fun I ↦ ((φ : R →+* S).map_det (A.submatrix id I)).symm
theorem maximalMinor_smul (c : R) (A : Matrix m n R) :
    (c • A).maximalMinor = c ^ Fintype.card m • A.maximalMinor :=
  funext fun I ↦ det_smul (A.submatrix id I) c
variable {A A' : Matrix m n K}
theorem maximalMinor_ne_zero_iff : A.maximalMinor ≠ 0 ↔ LinearIndependent K A.row :=
  Function.ne_iff.trans linearIndependent_iff_exists_det_ne_zero.symm
open Set Submodule in
theorem exists_maximalMinor_eq_smul (mem : ∀ i, A'.row i ∈ span K (range A.row)) :
    ∃ c : K, A'.maximalMinor = c • A.maximalMinor := by
  choose C eq using fun i ↦ (range_vecMulLinear A).ge (mem i)
  obtain rfl : of C * A = A' := funext eq
  exact ⟨(of C).det, funext fun I ↦ det_mul _ (A.submatrix id I)⟩
end Matrix
def Matrix.wedge : (n → R) →ₗ[R] (n → R) →ₗ[R] n × n → R := by
  refine .mk₂ R (fun y v p ↦ y p.1 * v p.2 - y p.2 * v p.1) ?_ ?_ ?_ ?_
  all_goals
    intros
    ext
    simp
    ring
theorem Matrix.wedge_apply (y v : n → R) (p : n × n) :
    wedge y v p = y p.1 * v p.2 - y p.2 * v p.1 := rfl
@[simp]
theorem Matrix.wedge_self (y : n → R) : wedge y y = 0 :=
  funext fun _ ↦ sub_eq_zero.2 (mul_comm ..)
def frameMinor (y : n → R) (v : m → n → R) : (m → n × n) → R :=
  (of fun s ↦ wedge y (v s)).maximalMinor
theorem frameMinor_map (y : n → R) (v : m → n → R) :
    frameMinor (φ ∘ y) (fun s ↦ φ ∘ v s) = φ ∘ frameMinor y v := by
  rw [frameMinor, frameMinor, ← maximalMinor_map]
  congr 1
  ext s p
  simp [wedge_apply]
theorem LinearIndependent.exists_det_ne_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    {v w : m → V} (hw : LinearIndependent K w) (mem : ∀ i, w i ∈ Submodule.span K (Set.range v)) :
    ∃ g : Matrix m m K, g.det ≠ 0 ∧ ∀ i, ∑ j, g i j • v j = w i := by
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (mem i)
  have rows : LinearIndependent K g := .of_comp (Fintype.linearCombination K v) <| by
    simpa [Function.comp_def, Fintype.linearCombination_apply, hg] using hw
  exact ⟨of g, rows.det_ne_zero, hg⟩
end

-- Lib.LinearAlgebra.BlockMatrix.TensorPower
section
open Function
namespace Matrix
variable {R : Type*} [CommRing R] {κ a b c : Type*} [Fintype κ]
def piKronecker (V : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  of fun I J ↦ ∏ k, V k (I k) (J k)
variable (κ) in
abbrev tensorPower (V : Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  piKronecker fun _ ↦ V
variable [DecidableEq κ]
theorem piKronecker_mul [Fintype b] (V : κ → Matrix a b R) (W : κ → Matrix b c R) :
    (piKronecker fun k ↦ V k * W k) = piKronecker V * piKronecker W := by
  ext I J
  simp [piKronecker, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
omit [DecidableEq κ] in
theorem piKronecker_one [DecidableEq a] : (piKronecker fun _ : κ ↦ (1 : Matrix a a R)) = 1 := by
  ext I J
  simp [piKronecker, Matrix.one_apply, Fintype.prod_boole, funext_iff]
theorem piKronecker_zero [DecidableEq a] (V : Fin 0 → Matrix a a R) : piKronecker V = 1 := rfl
variable [Fintype a]
open scoped Kronecker in
variable (a R) in
theorem exists_tensorPower_succ_eq_conj_kronecker [DecidableEq a] (r : ℕ) :
    ∃ A : Matrix (a × (Fin r → a)) (Fin (r + 1) → a) R, A * Aᵀ = 1 ∧ Injective A.mulVec ∧
      ∀ g : Matrix a a R, g.tensorPower (Fin (r + 1)) = Aᵀ * (g ⊗ₖ g.tensorPower (Fin r)) * A := by
  let e := (Fin.consEquiv fun _ : Fin (r + 1) ↦ a).symm
  refine ⟨submatrix 1 (Equiv.refl _) e, by simp, ?_, fun g ↦ ?_⟩
  · simpa [Injective, submatrix_mulVec_equiv] using e.symm.surjective.injective_comp_right
  · have reindex : g.tensorPower (Fin (r + 1)) = (g ⊗ₖ g.tensorPower (Fin r)).submatrix e e :=
      ext fun _ _ ↦ Fin.prod_univ_succ _
    rw [reindex, mul_submatrix_one, transpose_submatrix, transpose_one, one_submatrix_mul]
    rfl
theorem tensorPower_mulVec_maximalMinor (g : Matrix b a R) (A : Matrix κ a R) :
    g.tensorPower κ *ᵥ A.maximalMinor = (A * gᵀ).maximalMinor :=
  funext fun I ↦ (det_mul_eq_sum A (gᵀ.submatrix id I)).symm
end Matrix
end

-- Lib.Arithmetic.FewPrimes
section
theorem Nat.two_pow_card_primeFactors_le {N : ℕ} (pos : 0 < N) :
    2 ^ N.primeFactors.card ≤ N.divisors.card := by
  rw [Nat.card_divisors pos.ne']
  refine Finset.pow_card_le_prod _ _ _ fun p hp => ?_
  have ne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  omega
theorem Nat.card_primeFactors_le_of_le_two_pow {N t : ℕ} (pos : 0 < N) (le : N ≤ 2 ^ t) :
    N.primeFactors.card ≤ t := by
  grw [← Nat.pow_le_pow_iff_right one_lt_two, Nat.two_pow_card_primeFactors_le pos,
    N.card_divisors_le_self, le]
end
