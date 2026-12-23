import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M004
import Conjectures.Erdos.MerelAllDimensions.M010

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Valuation.Place.Specialization
section
abbrev sourceTypeUp0796.{u} {α : Sort u} (_ : α) : Sort u := α
namespace IsAlgHomOn
variable {R K F S ι : Type*} [CommRing R] [CommRing K] [CommRing F] [Algebra R K] [Algebra R F]
  [SetLike S K] [SubringClass S K] {A : S} {z : K → F} (h : IsAlgHomOn R z A) {x : ι → K}
include h
theorem specializesOver (hx : ∀ i, x i ∈ A) : SpecializesOver R x (z ∘ x) :=
  fun q zero ↦ by rw [Function.comp_def, ← h.map_aeval hx, zero, h.map_zero]
theorem specializesOver_of_apply_eq {y : ι → F} (value : ∀ i, x i ∈ A ∧ z (x i) = y i) :
    SpecializesOver R x y := by
  obtain rfl : z ∘ x = y := funext fun i ↦ (value i).2
  exact h.specializesOver fun i ↦ (value i).1
end IsAlgHomOn
namespace FunctionField
structure PartialMap (K F : Type*) [Field K] where
  domain : Subring K
  toFun : K → F
structure Specialization (K F : Type*) [Field K] [Field F] extends PartialMap K F,
    IsRingHomOn toFun domain
namespace Specialization
variable {K L F : Type*} [Field K] [Field L] [Field F] {z : Specialization K F}
instance : CoeFun (Specialization K F) fun _ ↦ K → F := ⟨fun z ↦ z.toFun⟩
@[simp] theorem toFun_one : z 1 = 1 :=
  z.map_one
@[simp] theorem map_zero : z 0 = 0 :=
  z.toIsRingHomOn.map_zero
def comap (z : Specialization K F) (A : Subring F) : Subring K :=
  A.comap z.toRingHom |>.map z.domain.subtype |>.copy {a ∈ z.domain | z a ∈ A}
    (Set.ext (by simp [and_comm]))
@[simp] theorem mem_comap {A : Subring F} {a : K} : a ∈ z.comap A ↔ a ∈ z.domain ∧ z a ∈ A := .rfl
def comp (π : Specialization L F) (z : Specialization K L) : Specialization K F where
  domain := z.comap π.domain
  toFun := π ∘ z
  map_one := by simp
  map_add ha hb := by simp [z.map_add ha.1 hb.1, π.map_add ha.2 hb.2]
  map_mul ha hb := by simp [z.map_mul ha.1 hb.1, π.map_mul ha.2 hb.2]
end Specialization
structure PlaceOver (k K S : Type*) [CommRing k] [Field K] [Field S] [Algebra k K]
    [Algebra k S] where
  ring : ValuationSubring K
  hom : ring →+* S
  [isLocalHom : IsLocalHom hom]
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  hom_algebraMap : ∀ c : k, hom ⟨algebraMap k K c, algebraMap_mem c⟩ = algebraMap k S c
namespace PlaceOver
instance srcUp07961 : sourceTypeUp0796 (@isLocalHom) := @isLocalHom
open MvPolynomial
variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
  (φ : PlaceOver k K S) {a : K}
open Classical in
noncomputable def toSpecialization : Specialization K S where
  domain := φ.ring.toSubring
  toFun a := if ha : a ∈ φ.ring then φ.hom ⟨a, ha⟩ else 0
  toIsRingHomOn := .of_ringHom (A := φ.ring.toSubring) φ.hom fun a ↦ dite_eq_left a.2
@[simp] theorem mem_domain_toSpecialization : a ∈ φ.toSpecialization.domain ↔ a ∈ φ.ring := Iff.rfl
theorem toSpecialization_of_mem (ha : a ∈ φ.ring) :
    φ.toSpecialization a = φ.hom ⟨a, ha⟩ := dite_eq_left ha
theorem toSpecialization_coe (a : φ.ring) :
    φ.toSpecialization a = φ.hom a := φ.toSpecialization_of_mem a.2
@[simp] theorem toSpecialization_algebraMap (c : k) :
    φ.toSpecialization (algebraMap k K c) = algebraMap k S c := by
  rw [φ.toSpecialization_of_mem (φ.algebraMap_mem c), φ.hom_algebraMap]
theorem isAlgHomOn : IsAlgHomOn k φ.toSpecialization φ.toSpecialization.domain :=
  ⟨φ.toSpecialization.toIsRingHomOn, φ.algebraMap_mem, φ.toSpecialization_algebraMap⟩
theorem toSpecialization_eq_zero_iff (ha : a ∈ φ.ring) :
    φ.toSpecialization a = 0 ↔ φ.ring.valuation a < 1 := by
  rw [φ.toSpecialization_of_mem ha, ← φ.ring.valuation_lt_one_iff ⟨a, ha⟩]
  simp [← isUnit_map_iff φ.hom]
variable {φ} in
theorem mem_of_toSpecialization_ne_zero (ha : φ.toSpecialization a ≠ 0) : a ∈ φ.ring :=
  of_not_not fun pole ↦ ha (dite_eq_right pole)
theorem valuation_eq_one_iff_toSpecialization_ne_zero :
    φ.ring.valuation a = 1 ↔ φ.toSpecialization a ≠ 0 := by
  by_cases ha : a ∈ φ.ring
  · rw [Ne, φ.toSpecialization_eq_zero_iff ha, not_lt]
    exact (φ.ring.valuation_le_one ⟨a, ha⟩).ge_iff_eq.symm
  · exact iff_of_false (ha <| φ.ring.mem_of_valuation_le_one a ·.le)
      (ha <| mem_of_toSpecialization_ne_zero ·)
variable {φ}
theorem inv_mem (ha : φ.toSpecialization a ≠ 0) : a⁻¹ ∈ φ.ring := by
  simp [← φ.ring.valuation_le_one_iff, φ.valuation_eq_one_iff_toSpecialization_ne_zero.2 ha]
variable (φ a) in
@[simp] theorem toSpecialization_inv : φ.toSpecialization a⁻¹ = (φ.toSpecialization a)⁻¹ := by
  by_cases unit : φ.toSpecialization a ≠ 0
  · exact φ.toSpecialization.map_inv (mem_of_toSpecialization_ne_zero unit) (inv_mem unit)
  · have inv_nonunit : ¬φ.toSpecialization a⁻¹ ≠ 0 := by
      simpa [← valuation_eq_one_iff_toSpecialization_ne_zero, -ne_eq] using unit
    simp_all
theorem inv_mem_and_eq_zero (pole : a ∉ φ.ring) : a⁻¹ ∈ φ.ring ∧ φ.toSpecialization a⁻¹ = 0 :=
  ⟨(φ.ring.mem_or_inv_mem a).resolve_left pole,
    of_not_not fun ne ↦ pole (by simpa using inv_mem ne)⟩
variable {R ι : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K] {x : ι → K}
theorem toSpecialization_aeval [Algebra R S] [IsScalarTower R k S] (hx : ∀ i, x i ∈ φ.ring)
    (p : MvPolynomial ι R) : φ.toSpecialization (aeval x p) = aeval (φ.toSpecialization ∘ x) p :=
  (φ.isAlgHomOn.restrictScalars R).map_aeval hx p
theorem specializesOver (hx : ∀ i, x i ∈ φ.ring) : SpecializesOver k x (φ.toSpecialization ∘ x) :=
  φ.isAlgHomOn.specializesOver hx
end PlaceOver
end FunctionField
end

-- Lib.Valuation.Place.Composite
section
open IsLocalRing
noncomputable section
namespace FunctionField.PlaceOver
variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
def composite (φ : PlaceOver k K S) (w : ValuationSubring S) : ValuationSubring K where
  toSubring := φ.toSpecialization.comap w.toSubring
  mem_or_inv_mem' a := by
    obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
    · simpa [zero] using φ.ring.mem_or_inv_mem a
    ·
      simpa [mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne] using w.mem_or_inv_mem _
variable {φ : PlaceOver k K S} {w : ValuationSubring S} {a : K}
theorem mem_composite : a ∈ φ.composite w ↔ a ∈ φ.ring ∧ φ.toSpecialization a ∈ w := Iff.rfl
variable (φ w) in
theorem composite_le : φ.composite w ≤ φ.ring := fun _ ↦ And.left
variable (φ w) in
theorem coe_mem_composite (a : φ.ring) : ↑a ∈ φ.composite w ↔ φ.hom a ∈ w := by
  simp [mem_composite, toSpecialization_coe]
theorem valuation_composite_lt_one_iff :
    (φ.composite w).valuation a < 1 ↔ a ∈ φ.ring ∧ w.valuation (φ.toSpecialization a) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    mem_composite, toSpecialization_inv]
  obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
  ·
    have nonunit : a ∈ φ.ring.nonunits ↔ a ∈ φ.ring :=
      ⟨(φ.ring.nonunits_subset ·), fun ha ↦ (φ.toSpecialization_eq_zero_iff ha).1 zero⟩
    simpa [zero, φ.ring.mem_nonunits_iff_or] using nonunit
  ·
    have a_ne : a ≠ 0 := fun zero ↦ by simp [zero] at ne
    simp [a_ne, ne, mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne]
end FunctionField.PlaceOver
namespace ValuationSubring
open FunctionField
variable {K : Type*} [Field K] (V : ValuationSubring K)
def place : PlaceOver ℤ K (ResidueField V) where
  ring := V
  hom := residue V
  algebraMap_mem := by simp
  hom_algebraMap n := (map_intCast (residue V) n).trans (eq_intCast _ n).symm
theorem exists_composite_valuation_lt_one {R : Type*} [CommRing R] [IsLocalRing R]
    {U : ValuationSubring K} (ι : R →+* K) (hU : ∀ a, ι a ∈ U) :
    ∃ A : ValuationSubring (ResidueField U), (∀ a, ι a ∈ U.place.composite A) ∧
      ∀ a ∈ maximalIdeal R, (U.place.composite A).valuation (ι a) < 1 := by
  obtain ⟨A, centre⟩ := (maximalIdeal R).exists_valuationSubring_lt_one_iff
    ((residue U).comp (ι.codRestrict U hU)) (le_maximalIdeal (RingHom.ker_ne_top _))
  refine ⟨A, fun a ↦ (U.place.coe_mem_composite A ⟨ι a, hU a⟩).2 (centre a).1, fun a ha ↦ ?_⟩
  rw [U.place.valuation_composite_lt_one_iff, U.place.toSpecialization_of_mem (hU a)]
  exact ⟨hU a, (centre a).2.mpr ha⟩
end ValuationSubring
theorem FunctionField.exists_placeOver_ring_eq.{u} {k : Type*} {K : Type u} [Field k] [Field K]
    [Algebra k K] {O : ValuationSubring K} (hk : O.IsOver k) :
    ∃ (S : Type u) (_ : Field S) (_ : Algebra k S) (φ : PlaceOver k K S), φ.ring = O := by
  let algebra : Algebra k (ResidueField O) :=
    ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
  exact ⟨_, _, algebra, { O.place with algebraMap_mem := hk, hom_algebraMap _ := rfl }, rfl⟩
end
end

-- Lib.Valuation.Place.Chevalley
section
open IsLocalRing FunctionField
variable {A K E : Type*} [CommRing A] [Field K] [Field E] [IsAlgClosed E]
theorem Subring.exists_minimal_valuationSubring (S : Subring K) :
    ∃ O : ValuationSubring K, Minimal (S ≤ ·.toSubring) O := by
  refine zorn_le₀ (α := (ValuationSubring K)ᵒᵈ) {V : ValuationSubring K | S ≤ V.toSubring}
    fun (c : Set (ValuationSubring K)) subset chain ↦ ?_
  have mem_or_inv_mem (x : K) : (∀ V ∈ c, x ∈ V) ∨ ∀ V ∈ c, x⁻¹ ∈ V := by
    by_contra! ⟨⟨V, hV, notMem⟩, W, hW, inv_notMem⟩
    obtain le | le : W ≤ V ∨ V ≤ W := chain.total hV hW
    · exact (W.mem_or_inv_mem x).elim (notMem <| le ·) inv_notMem
    · exact (V.mem_or_inv_mem x).elim notMem (inv_notMem <| le ·)
  exact ⟨⟨⨅ V ∈ c, V.toSubring, by simpa using mem_or_inv_mem⟩, show S ≤ _ from le_iInf₂ subset,
    fun V ↦ biInf_le ValuationSubring.toSubring⟩
theorem RingHom.exists_valuationSubring_isIntegral_residue (φ : A →+* K) :
    ∃ (O : ValuationSubring K) (ψ : A →+* O),
      O.subtype.comp ψ = φ ∧ ((residue O).comp ψ).IsIntegral := by
  obtain ⟨O, minimal⟩ := φ.range.exists_minimal_valuationSubring
  let ψ : A →+* O := φ.codRestrict O fun a ↦ minimal.prop ⟨a, rfl⟩
  let := ((residue O).comp ψ).toAlgebra
  refine ⟨O, ψ, rfl, residue_surjective.forall.2 fun x ↦
    isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_⟩
  have le : O ≤ O.place.composite U := minimal.le_of_le
    (Set.range_subset_iff.2 fun a ↦ (O.place.coe_mem_composite U (ψ a)).2 (hU a))
    (O.place.composite_le U)
  exact (O.place.coe_mem_composite U x).1 (le x.2)
theorem RingHom.exists_valuationSubring_comp_eq (j : A →+* K) (f : A →+* E)
    (h : ∀ a, j a = 0 → f a = 0) :
    ∃ (V : ValuationSubring K) (ψ : A →+* V) (π : V →+* E),
      IsLocalHom π ∧ V.subtype.comp ψ = j ∧ π.comp ψ = f := by
  let p := RingHom.ker f
  have := RingHom.ker_isPrime f
  let S := Localization.AtPrime p
  let jₛ : S →+* K := IsLocalization.lift (M := p.primeCompl) (g := j)
    fun a ↦ Ne.isUnit fun zero ↦ a.2 (h a zero)
  let fₛ : S →+* E := IsLocalization.lift (M := p.primeCompl) (g := f) fun a ↦ Ne.isUnit a.2
  obtain ⟨V, ψ, restricts, integral⟩ := jₛ.exists_valuationSubring_isIntegral_residue
  algebraize [(residue V).comp ψ]
  have ker_le : RingHom.ker (algebraMap S (ResidueField V)) ≤ RingHom.ker fₛ := calc
    _ ≤ maximalIdeal S := le_maximalIdeal (RingHom.ker_ne_top _)
    _ = p.map (algebraMap A S) := Localization.AtPrime.map_eq_maximalIdeal.symm
    _ ≤ RingHom.ker fₛ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa [fₛ]
  obtain ⟨z, value : (z.comp (residue V)).comp ψ = fₛ⟩ :=
    IsAlgClosed.exists_ringHom_extend_of_isIntegral fₛ ker_le
  exact ⟨V, ψ.comp (algebraMap A S), z.comp (residue V), inferInstance,
    by simp [← comp_assoc, restricts, value, jₛ, fₛ]⟩
theorem AlgHom.exists_placeOver {R : Type*} [CommRing R] [Algebra R A] [Algebra R K] [Algebra R E]
    (j : A →ₐ[R] K) (f : A →ₐ[R] E) (h : ∀ a, j a = 0 → f a = 0) :
    ∃ π : PlaceOver R K E, ∀ a, j a ∈ π.ring ∧ π.toSpecialization (j a) = f a := by
  obtain ⟨V, ψ, hom, _, restricts, value⟩ :=
    j.toRingHom.exists_valuationSubring_comp_eq f.toRingHom h
  have coe (a : A) : ψ a = j a := congr($restricts a)
  let π : PlaceOver R K E :=
    { ring := V
      hom
      algebraMap_mem c := by simp [← j.commutes, ← coe]
      hom_algebraMap c := by simpa [← j.commutes, ← coe] using congr($value (algebraMap R A c)) }
  refine ⟨π, fun a ↦ ?_⟩
  rw [← coe, π.toSpecialization_coe (ψ a)]
  exact ⟨(ψ a).2, congr($value a)⟩
theorem Subring.exists_valuationSubring_mem_iff {F : Type*} [Field F] (A : Subring K) (f : A →+* F)
    (V : ValuationSubring F) : ∃ O : ValuationSubring K, ∀ a : A, ↑a ∈ O ↔ f a ∈ V := by
  let Ω := AlgebraicClosure F
  obtain ⟨W, rfl⟩ := V.exists_liesOver (L := Ω)
  obtain ⟨π, hπ : ∀ a : A, a.1 ∈ π.ring ∧ π.toSpecialization a = algebraMap F Ω (f a)⟩ :=
    A.subtype.toIntAlgHom.exists_placeOver ((algebraMap F Ω).comp f).toIntAlgHom
      (by simp +contextual)
  exact ⟨π.composite W, fun a ↦ by simp [PlaceOver.mem_composite, hπ a]⟩
end

-- Lib.Curve.FunctionField
section
open IntermediateField Module
section
namespace Curve
end Curve
open Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem Curve.trdeg_eq_one_of_isAlgebraic_adjoin {x : K} (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ K] : Algebra.trdeg k K = 1 := by
  have basis : IsTranscendenceBasis k fun _ : Unit ↦ x := by
    rwa [(algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const, ← isAlgebraic_adjoin_iff_top]
  simpa using basis.lift_cardinalMk_eq_trdeg.symm
theorem Transcendental.isTranscendenceBasis (σ : Type*) [Unique σ] {x : K}
    (hx : Transcendental k x) (trdeg : Algebra.trdeg k K = 1) :
    IsTranscendenceBasis k fun _ : σ ↦ x :=
  (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simp [trdeg])
theorem Curve.IsSeparating.isTranscendenceBasis {t : K} (ht : IsSeparating k t) :
    IsTranscendenceBasis k fun _ : Unit ↦ t :=
  have := ht.finite
  ht.transcendental.isTranscendenceBasis Unit (trdeg_eq_one_of_isAlgebraic_adjoin ht.transcendental)
variable (k K) in
theorem Curve.IsFunctionField.trdeg_eq [IsFunctionField k K] : Algebra.trdeg k K = 1 :=
  have ⟨_, transcendental, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  trdeg_eq_one_of_isAlgebraic_adjoin transcendental
instance Curve.IsFunctionField.essFiniteType (k K : Type*) [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] : Algebra.EssFiniteType k K :=
  have ⟨t, _, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  .comp k k⟮t⟯ K
theorem Curve.finiteDimensional_adjoin [IsFunctionField k K] {f : K} (hf : Transcendental k f) :
    FiniteDimensional k⟮f⟯ K :=
  have basis := hf.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq k K)
  Set.range_const (ι := Unit) ▸ basis.finiteDimensional_adjoin
theorem Curve.IsFunctionField.of_trdeg_eq_one [PerfectField k] [Algebra.EssFiniteType k K]
    (trdeg : Algebra.trdeg k K = 1) : IsFunctionField k K := by
  obtain ⟨s, basis, separable⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    rw [← Finset.card_eq_one]
    simpa [trdeg] using basis.cardinalMk_eq_trdeg
  rw [Finset.coe_singleton] at separable
  have fg_adjoin : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact ⟨t,
    { transcendental := basis.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
      finite := Algebra.finite_of_essFiniteType_of_isAlgebraic
      separable := separable }⟩
theorem Curve.IsFunctionField.of_finiteDimensional [PerfectField k] {x : K} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ K] : IsFunctionField k K :=
  have : Algebra.EssFiniteType k K := .comp k k⟮x⟯ K
  .of_trdeg_eq_one (trdeg_eq_one_of_isAlgebraic_adjoin hx)
variable (k) in
abbrev Curve.IsTame (x : K) : Prop := NeZero ((finrank k⟮x⟯ K).factorial : k)
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩
theorem Curve.IsTame.intCast_ne_zero {x : K} [IsTame k x] {e : ℤ} (ne : e ≠ 0)
    (le : |e| ≤ finrank k⟮x⟯ K) : (e : k) ≠ 0 :=
  have dvd : e ∣ (finrank k⟮x⟯ K).factorial :=
    Int.natAbs_dvd.1 (mod_cast Nat.dvd_factorial (by omega) (by grind))
  ne_zero_of_dvd_ne_zero (mod_cast NeZero.ne _) (Int.cast_dvd_cast _ _ dvd)
theorem Curve.IsTame.cast_finrank_ne_zero [IsFunctionField k K] {x : K} [IsTame k x]
    (hx : Transcendental k x) : (finrank k⟮x⟯ K : k) ≠ 0 :=
  have := finiteDimensional_adjoin hx
  ne_zero_of_dvd_ne_zero (NeZero.ne _) (Nat.cast_dvd_cast (Nat.dvd_factorial finrank_pos le_rfl))
theorem Curve.isSeparating_of_tame [IsFunctionField k K] {f : K} [IsTame k f]
    (hf : Transcendental k f) : IsSeparating k f := by
  have := finiteDimensional_adjoin hf
  refine ⟨hf, this, by_contra fun inseparable ↦ ?_⟩
  have trace : algebraMap k k⟮f⟯ (finrank k⟮f⟯ K) = 0 := by
    simpa [Algebra.trace_eq_zero_of_not_isSeparable inseparable] using
      (Algebra.trace_algebraMap (S := K) (1 : k⟮f⟯)).symm
  exact IsTame.cast_finrank_ne_zero hf ((map_eq_zero _).1 trace)
theorem Curve.IsSeparating.inv {t : K} (ht : IsSeparating k t) : IsSeparating k t⁻¹ where
  transcendental := IsAlgebraic.inv_iff.not.mpr ht.transcendental
  finite := adjoin_simple_inv (k := k) t ▸ ht.finite
  separable := adjoin_simple_inv (k := k) t ▸ ht.separable
theorem Curve.IsFunctionField.exists_isSeparating_mem (k : Type*) [Field k] [Algebra k K]
    [IsFunctionField k K] (V : ValuationSubring K) : ∃ t ∈ V, IsSeparating k t := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  obtain mem | inv_mem := V.mem_or_inv_mem t
  · exact ⟨t, mem, ht⟩
  · exact ⟨t⁻¹, inv_mem, ht.inv⟩
theorem Curve.IsSeparating.of_adjoin_eq_top {t : K} (ht : Transcendental k t) (top : k⟮t⟯ = ⊤) :
    IsSeparating k t where
  transcendental := ht
  finite := Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 top)
  separable := ⟨fun x ↦ isSeparable_algebraMap (⟨x, top.ge trivial⟩ : k⟮t⟯)⟩
variable (k) in
theorem Curve.isSeparating_X : IsSeparating k (RatFunc.X : RatFunc k) :=
  .of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X
instance : IsFunctionField k (RatFunc k) := ⟨_, isSeparating_X k⟩
end
end

-- Lib.Growth.Exponential
section
namespace GrowthScale
section Scales
variable (σ : GrowthScale) (s : ℕ)
def exp (b : ℕ) [b.AtLeastTwo] : GrowthScale where
  dim := σ.size
  size s := b ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self Nat.AtLeastTwo.one_lt).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s :=
    (pow_mul ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos b) (σ.mul_self_le s))
@[simp] theorem dim_exp : (σ.exp 2).dim s = σ s := rfl
@[simp] theorem size_exp : σ.exp 2 s = 2 ^ σ s := rfl
theorem le_dim_pow (X : ℕ) : σ s ≤ (σ.exp (X + 2)).dim s := le_rfl
theorem add_two_le_pow (X : ℕ) : X + 2 ≤ σ.exp (X + 2) s :=
  Nat.le_self_pow (Nat.ne_zero_of_lt (σ.two_le s)) _
theorem le_pow (X : ℕ) : X ≤ σ.exp (X + 2) s := le_self_add.trans (σ.add_two_le_pow s X)
theorem pow_le_two_mul_pow {X : ℕ} (pos : 0 < X) : σ.exp (X + 2) s ≤ (2 * X) ^ σ (s + 1) :=
  calc (X + 2) ^ σ s ≤ ((2 * X) ^ 2) ^ σ s := Nat.pow_le_pow_left (by nlinarith) _
    _ = (2 * X) ^ (2 * σ s) := (pow_mul ..).symm
    _ ≤ (2 * X) ^ σ (s + 1) := Nat.pow_le_pow_right (by omega) (mul_le (σ.two_le s) le_rfl)
theorem Absorbs.dimAbsorbs_pow {σ : GrowthScale} {f : ℕ → ℕ} (hσ : σ.Absorbs f) (X : ℕ) :
    (σ.exp (X + 2)).DimAbsorbs f :=
  fun s x hx => (hσ s x hx).trans (σ.dim_le_size _)
def expSameDim : GrowthScale where
  dim := σ.dim
  size s := 2 ^ σ s
  two_le_dim := σ.two_le_dim
  dim_le_size s := le_two_pow_of_le (σ.dim_le_size s)
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := (σ.exp 2).pow_le_size_succ_of_le_dim le_rfl (σ.dim_le_size s)
@[simp] theorem dim_expSameDim : σ.expSameDim.dim s = σ.dim s := rfl
@[simp] theorem size_expSameDim : σ.expSameDim s = 2 ^ σ s := rfl
end Scales
variable {σ : GrowthScale} {s t a b : ℕ}
theorem le_two_pow_of_le_two_pow (ha : a ≤ 2 ^ σ s) (hst : s ≤ t) : a ≤ 2 ^ σ t :=
  (σ.exp 2).le_size_of_level_le ha hst
theorem add_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a + b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).add_le ha hb
theorem mul_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a * b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).mul_le ha hb
theorem pow_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ σ s) : a ^ b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).pow_le_size_succ_of_le_dim ha hb
theorem factorial_le_two_pow (ha : a ≤ σ s) : a.factorial ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).factorial_le ha
end GrowthScale
end

-- Lib.Growth.Ackermann
section
namespace Growth
theorem eq_tower {f : ℕ → ℕ → ℕ} (zero : ∀ x, f 0 x = x)
    (succ : ∀ k x, f (k + 1) x = 2 ^ f k x) : f = tower := by
  ext k x
  induction k with
  | zero => exact zero x
  | succ k ih => rw [succ, ih, tower]
theorem tower_eq_iterate (k x : ℕ) : tower k x = (2 ^ ·)^[k] x := by
  rw [← eq_tower (fun _ => rfl) (Function.iterate_succ_apply' _)]
theorem tower_tower (k l x : ℕ) : tower k (tower l x) = tower (k + l) x := by
  simp only [tower_eq_iterate, Function.iterate_add_apply]
theorem tower_strictMono (k : ℕ) : StrictMono (tower k) :=
  funext (tower_eq_iterate k) ▸ (pow_right_strictMono₀ one_lt_two).iterate k
theorem tower_mono {k l x y : ℕ} (hkl : k ≤ l) (hxy : x ≤ y) : tower k x ≤ tower l y :=
  calc tower k x ≤ tower k y := (tower_strictMono k).monotone hxy
    _ ≤ tower l y :=
      monotone_nat_of_le_succ (f := (tower · y)) (fun _ => Nat.lt_two_pow_self.le) hkl
theorem two_pow_mul_tower_le (k n x : ℕ) : 2 ^ n * tower (k + 1) x ≤ tower (k + 1) (x + n) := by
  rw [tower, tower, ← pow_add, add_comm x]
  exact Nat.pow_le_pow_right two_pos ((tower_strictMono k).add_le_nat n x)
theorem le_tower (k x : ℕ) : x ≤ tower k x := tower_mono k.zero_le le_rfl
theorem two_pow_le_ack_three (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  omega
theorem ack_le_ack_succ_succ {m s x : ℕ} (hx : x ≤ ack (m + 1) s) : ack m x ≤ ack (m + 1) (s + 1) :=
  (ack_mono_right m hx).trans_eq (ack_succ_succ m s).symm
theorem pow_self_le_ack_three (x : ℕ) : x ^ x ≤ ack 3 (ack 3 x) :=
  have square_le : x * x ≤ ack 3 x := by
    grind [ack_three, x.sq_le_two_pow_succ]
  calc x ^ x ≤ 2 ^ (x * x) := x.pow_le_two_pow_mul x
    _ ≤ 2 ^ ack 3 x := Nat.pow_le_pow_right two_pos square_le
    _ ≤ ack 3 (ack 3 x) := two_pow_le_ack_three _
theorem pow_self_le_ack {m : ℕ} (hm : 4 ≤ m) (x : ℕ) : x ^ x ≤ ack m x := by
  refine le_trans ?_ (ack_mono_left x hm)
  rcases x with _ | x
  · exact ack_pos 4 0
  calc (x + 1) ^ (x + 1) ≤ ack 3 (ack 3 (x + 1)) := pow_self_le_ack_three _
    _ ≤ ack 4 (x + 1) := ack_le_ack_succ_succ (ack_succ_right_le_ack_succ_left 3 x)
theorem add_le_ack_five (x : ℕ) : x + 65533 ≤ ack 5 x := by
  have zero : ack 5 0 = 65533 := by
    rw [ack_succ_zero, ack_succ_succ, ack_succ_zero, ack_three, ack_three]
    norm_num
  simpa [zero, add_comm] using (ack_strictMono_right 5).add_le_nat x 0
theorem ack_le_ack_succ_of_le_mul_sq {m t g : ℕ} (ht : t ≤ 2 ^ 64 * (g + 2) ^ 2)
    (hm : 5 ≤ m := by omega) : ack m t ≤ ack (m + 1) (g + 1) := by
  have large := add_le_ack_five g
  set x := ack 5 g
  apply ack_le_ack_succ_succ
  calc t ≤ x ^ 64 * x ^ 2 := ht.trans (by gcongr <;> omega)
    _ ≤ x ^ x := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 5 (g + 1) := (pow_self_le_ack le_rfl x).trans_eq (ack_succ_succ 4 g).symm
    _ ≤ ack (m + 1) g := (ack_mono_left _ hm).trans (ack_succ_right_le_ack_succ_left m g)
theorem ack_ack_add_le_ack_succ {m t b g : ℕ} (le : t + b ≤ 2 ^ 64 * (g + 2))
    (hm : 5 ≤ m := by omega) : ack m (ack m t + b) ≤ ack (m + 1) (g + 2) := by
  apply ack_le_ack_succ_succ
  calc ack m t + b
    _ ≤ ack m (b + t) := (add_comm ..).trans_le ((ack_strictMono_right m).add_le_nat ..)
    _ ≤ ack (m + 1) (g + 1) := ack_le_ack_succ_of_le_mul_sq (by lia)
end Growth
namespace GrowthScale
open Growth
theorem mul_tower_le (σ : GrowthScale) {s h x : ℕ} (hx : x ≤ 2 ^ σ s) :
    x * tower (h + 1) (σ s) ≤ tower (h + 1) (σ (s + 1)) := by
  grw [hx, two_pow_mul_tower_le]
  exact tower_mono le_rfl (σ.add_le le_rfl le_rfl)
def fixedTower (h : ℕ) : GrowthScale where
  dim := tower (h + 2)
  size := tower (h + 3)
  two_le_dim _ := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  dim_le_size _ := tower_mono (by omega) le_rfl
  two_mul_dim_le := two_pow_mul_tower_le (h + 1) 1
  size_pow_dim_le s :=
    calc tower (h + 3) s ^ tower (h + 2) s = 2 ^ 2 ^ (2 ^ 1 * tower (h + 1) s) := by
          simp only [tower, pow_one, two_mul, pow_add, pow_mul]
      _ ≤ 2 ^ 2 ^ tower (h + 1) (s + 1) := by grw [two_pow_mul_tower_le]
def ofPowSelfLE (u : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ u s)
    (step : ∀ s : ℕ, u s ^ u s ≤ u (s + 1)) : GrowthScale where
  dim := u
  size := u
  two_le_dim := two_le
  dim_le_size _ := le_rfl
  two_mul_dim_le s := by grw [two_le s, Nat.mul_le_pow (Nat.ne_of_gt (two_le s)), step]
  size_pow_dim_le := step
def ackermann (m : ℕ) (hm : 4 ≤ m) : GrowthScale :=
  ofPowSelfLE (ack (m + 1)) (one_lt_ack_succ_left m)
    fun s => (pow_self_le_ack hm _).trans_eq (ack_succ_succ m s).symm
theorem absorbs_ackermann {m : ℕ} (hm : 4 ≤ m) : (ackermann m hm).Absorbs (ack m) :=
  fun _ _ => ack_le_ack_succ_succ
variable {σ : GrowthScale} {m n s a : ℕ}
theorem Absorbs.of_ack_le (hσ : σ.Absorbs (ack n)) (hmn : m ≤ n) : σ.Absorbs (ack m) :=
  hσ.mono fun x => ack_mono_left x hmn
theorem Absorbs.id_of_ack (hσ : σ.Absorbs (ack m)) : σ.Absorbs id :=
  hσ.mono fun x => (lt_ack_right m x).le
theorem DimAbsorbs.two_pow_of_ack (hσ : σ.DimAbsorbs (ack (m + 3))) : σ.DimAbsorbs (2 ^ ·) :=
  fun s x hx => ((two_pow_le_ack_three x).trans (ack_mono_left x le_add_self)).trans (hσ s x hx)
theorem Absorbs.tower_le (hσ : σ.Absorbs id) (ha : a ≤ σ s) (k : ℕ) :
    tower k a ≤ σ (s + 2 * k) := by
  rw [tower_eq_iterate]
  exact Nat.iterate_le_apply_add_mul
    (fun _ _ hx => hσ.le_of_le_two_pow (Nat.pow_le_pow_right two_pos hx)) ha k
theorem Absorbs.exists_absorbed_growthScale_of_ack_succ (hσ : σ.Absorbs (ack (m + 1)))
    (hm : 4 ≤ m) :
    ∃ τ : GrowthScale, τ.Absorbs (ack m) ∧ σ.Absorbs τ :=
  ⟨ackermann m hm, absorbs_ackermann hm, hσ⟩
theorem exists_absorbs_le_ack (k m : ℕ) (hk : 4 ≤ k := by norm_num)
    (hm : k + 2 ≤ m := by norm_num) : ∃ σ : GrowthScale, σ.Absorbs (ack k) ∧
      ∀ {t x : ℕ}, t < 10 ^ 19 * x → σ t ≤ ack m x := by
  refine ⟨ackermann k hk, absorbs_ackermann hk, fun {t x} lt => ?_⟩
  obtain _ | x := x
  · omega
  exact (Growth.ack_le_ack_succ_of_le_mul_sq (by lia)).trans (ack_mono_left _ hm)
theorem Absorbs.exists_between (hσ : σ.Absorbs (ack (m + 2))) (s : ℕ) (hm : 4 ≤ m := by norm_num) :
    ∃ (τ : GrowthScale) (t : ℕ), τ.Absorbs (ack m) ∧ σ s ≤ τ t ∧ τ (t + 10 ^ 19) ≤ σ (s + 1) := by
  obtain ⟨τ, hτ, le⟩ := exists_absorbs_le_ack m (m + 2) hm le_rfl
  refine ⟨τ, σ s, hτ, τ.strictMono.le_apply, ?_⟩
  calc τ (σ s + 10 ^ 19) ≤ ack (m + 2) (σ s) := le (by linarith [σ.two_le s])
    _ ≤ σ (s + 1) := hσ.iterate_le le_rfl 1
theorem Absorbs.exists_absorbs_id (hσ : σ.Absorbs (ack 4)) :
    ∃ τ : GrowthScale, τ.Absorbs id ∧ ∀ {s a : ℕ}, a ≤ σ s → τ a ≤ σ (s + 2) := by
  let u (t : ℕ) := ack 4 (2 * t)
  have step (t) : u t ^ u t ≤ u (t + 1) :=
    calc u t ^ u t ≤ ack 3 (ack 3 (u t)) := pow_self_le_ack_three _
      _ = u (t + 1) := by simp only [u, mul_add_one, ack_succ_succ]
  let τ := ofPowSelfLE u (fun _ => one_lt_ack_succ_left 3 _) step
  refine ⟨τ, fun t _ hx => hx.trans (τ.mono t.le_succ), fun {s a} ha => ?_⟩
  have double : 2 * a ≤ σ (s + 1) := (two_mul a).trans_le (σ.add_le ha ha)
  exact hσ.iterate_le double 1
theorem DimAbsorbs.polySameDim_le_pow_dim {X r : ℕ} (hσ : σ.DimAbsorbs (ack 4)) (le : σ s ≤ X) :
    σ.polySameDim X r ≤ X ^ σ.dim (r + 5) := by
  have two_le : 2 ≤ X := (σ.two_le s).trans le
  have exponent_le : σ.dim r ^ (r + 1) ≤ σ.dim (r + 5) :=
    hσ.two_pow_of_ack.pow_le_dim_add_three (σ.dim_mono le_self_add)
      (le_dim_of_le_add_two (by omega))
  exact (σ.polySameDim_le_pow two_le _).trans (Nat.pow_le_pow_right (by omega) exponent_le)
end GrowthScale
namespace Size
def 𝒮 : GrowthScale := .ackermann 4 le_rfl
theorem absorbs_ack : 𝒮.Absorbs (ack 4) := GrowthScale.absorbs_ackermann le_rfl
theorem absorbs_id : 𝒮.Absorbs id := absorbs_ack.id_of_ack
end Size
end

-- Lib.Polynomial.Homogeneous.Homogenize
alias Up0640_funext_iff := funext_iff
section
section
namespace MvPolynomial
end MvPolynomial
open MvPolynomial
theorem MvPolynomial.IsWeightedHomogeneous.of_support_subset {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ R} {g : MvPolynomial σ S}
    (hf : f.IsWeightedHomogeneous w d) (subset : g.support ⊆ f.support) :
    g.IsWeightedHomogeneous w d :=
  fun _ ne => hf (mem_support_iff.1 (subset (mem_support_iff.2 ne)))
theorem MvPolynomial.IsWeightedHomogeneous.rename {σ τ R : Type*} [CommSemiring R] {w : τ → ℕ}
    {e : σ → τ} {P : MvPolynomial σ R} {d} (hP : P.IsWeightedHomogeneous (w ∘ e) d) :
    (rename e P).IsWeightedHomogeneous w d := fun m ne ↦ by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ ne
  exact (Finsupp.linearCombination_mapDomain ..).trans (hP hu)
theorem MvPolynomial.IsWeightedHomogeneous.smul_const {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → ℕ} {e} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w e)
    (a : M) : f.IsWeightedHomogeneous (w · • a) (e • a) :=
  fun _ ne ↦ by simp [← hf ne, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]
variable {R A ι τ : Type*} [CommRing R] [CommRing A]
noncomputable def MvPolynomial.homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)
theorem MvPolynomial.isHomogeneous_homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    (homogenize b T e f).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] using
    (isHomogeneous_X_pow b (e - i)).mul
      ((homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := T))
section Value
variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}
theorem MvPolynomial.aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [Up0640_funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]
theorem MvPolynomial.eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy
variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]
theorem MvPolynomial.aeval_homogenize_of_ne_zero (degree_le : f.totalDegree ≤ e) {y : ι → K} (hy : y b ≠ 0) :
    aeval y (homogenize b T e f) = y b ^ e * aeval (fun l ↦ y (T l) / y b) f :=
  aeval_homogenize degree_le fun _ ↦ (div_mul_cancel₀ _ hy).symm
theorem MvPolynomial.aeval_X_mul_homogenize_eq_zero_iff (degree_le : f.totalDegree ≤ e) (y : ι → K) :
    aeval y (X b * homogenize b T e f) = 0 ↔ y b = 0 ∨ aeval (fun l ↦ y (T l) / y b) f = 0 := by
  by_cases hy : y b = 0 <;> simp [aeval_homogenize_of_ne_zero degree_le, hy]
theorem MvPolynomial.exists_isHomogeneous_aeval_eq_zero_iff (b : ι) (T : τ → ι) (degree_le : f.totalDegree ≤ e) :
    ∃ H : MvPolynomial ι R, H.IsHomogeneous (1 + e) ∧ ∀ {K : Type} [Field K] [Algebra R K]
      (y : ι → K), aeval y H = 0 ↔ y b = 0 ∨ aeval (fun l ↦ y (T l) / y b) f = 0 :=
  ⟨_, (isHomogeneous_X ..).mul (isHomogeneous_homogenize ..),
    aeval_X_mul_homogenize_eq_zero_iff degree_le⟩
theorem SpecializesOver.div_of_forall_isHomogeneous {x : ι → K} {y : ι → L}
    (relations : ∀ (a : MvPolynomial ι R) e, a.IsHomogeneous e → MvPolynomial.aeval x a = 0 → MvPolynomial.aeval y a = 0)
    (hy : y b ≠ 0) : SpecializesOver R (x · / x b) (y · / y b) := by
  intro p hp
  have hx : x b ≠ 0 := by simpa [hy] using relations (X b) 1 (isHomogeneous_X R b)
  have zero : MvPolynomial.aeval y (homogenize b id p.totalDegree p) = 0 :=
    relations _ _ (isHomogeneous_homogenize ..)
      (by simp [aeval_homogenize_of_ne_zero le_rfl hx, hp])
  simpa [aeval_homogenize_of_ne_zero le_rfl hy, hy] using zero
end Value
noncomputable def MvPolynomial.dehomogenize : MvPolynomial (Option τ) R →ₐ[R] MvPolynomial τ R :=
  aeval fun o => o.elim 1 X
theorem MvPolynomial.aeval_dehomogenize [Algebra R A] {x : Option τ → A} (one : x none = 1)
    (H : MvPolynomial (Option τ) R) : aeval (x ∘ some) (dehomogenize H) = aeval x H := by
  rw [dehomogenize, comp_aeval_apply]
  congr 2 with (_ | i) <;> simp [one]
variable {H : MvPolynomial (Option τ) R} {d : ℕ}
theorem MvPolynomial.IsHomogeneous.aeval_div_dehomogenize {L : Type*} [Field L] [Algebra R L]
    (hH : H.IsHomogeneous d) {y : Option τ → L} (hy : y none ≠ 0) :
    MvPolynomial.aeval (fun i => y (some i) / y none) (dehomogenize H) =
      MvPolynomial.aeval y H / y none ^ d :=
  (aeval_dehomogenize (x := fun o => y o / y none) (div_self hy) H).trans (hH.aeval_div y _)
theorem MvPolynomial.dehomogenize_monomial (ν : Option τ →₀ ℕ) (r : R) :
    dehomogenize (monomial ν r) = monomial ν.some r := by
  rw [dehomogenize, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ ↦ pow_add _]
  simp [monomial_eq]
theorem MvPolynomial.map_dehomogenize (φ : R →+* A) (H : MvPolynomial (Option τ) R) :
    map φ (dehomogenize H) = dehomogenize (map φ H) := by
  induction H using induction_on' <;> simp [*, dehomogenize_monomial]
theorem MvPolynomial.exists_dehomogenize_eq {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    ∃ H : MvPolynomial (Option τ) R, H.IsHomogeneous d ∧ dehomogenize H = p := by
  refine ⟨homogenize none some d p, isHomogeneous_homogenize .., ?_⟩
  rw [dehomogenize, aeval_homogenize hp (x := X)] <;> simp
theorem MvPolynomial.IsHomogeneous.totalDegree_dehomogenize_le (hH : H.IsHomogeneous d) :
    (dehomogenize H).totalDegree ≤ d := by
  have linear : ∀ o : Option τ, (o.elim 1 X : MvPolynomial τ R).totalDegree ≤ 1 :=
    Option.forall.2 ⟨by simp, fun j ↦ (isHomogeneous_X R j).totalDegree_le⟩
  grw [dehomogenize, totalDegree_aeval_le_mul linear, hH.totalDegree_le, mul_one]
theorem MvPolynomial.map_dehomogenize_homogeneousSubmodule (d : ℕ) :
    (homogeneousSubmodule (Option τ) R d).map dehomogenize.toLinearMap =
      restrictTotalDegree τ R d := by
  ext p
  rw [mem_restrictTotalDegree]
  exact ⟨fun ⟨_, form, eq⟩ ↦ eq ▸ form.totalDegree_dehomogenize_le, exists_dehomogenize_eq⟩
theorem Finsupp.optionElim_sub_degree_some {a : Option τ →₀ ℕ} (ha : a.weight 1 = d) :
    a.some.optionElim (d - a.some.degree) = a := by
  have degree_eq : a none + a.some.degree = d := by
    rw [← ha, Finsupp.weight_apply, Finsupp.sum_option_index _ _ (by simp) (by simp)]
    simp [Finsupp.degree_apply, Finsupp.sum]
  rw [← degree_eq, Nat.add_sub_cancel, a.optionElim_some]
theorem MvPolynomial.IsHomogeneous.coeff_dehomogenize (hH : H.IsHomogeneous d) (μ : τ →₀ ℕ) :
    (dehomogenize H).coeff μ = H.coeff (μ.optionElim (d - μ.degree)) := by
  classical
  induction hH using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | monomial a r weight_eq =>
    have same : a.some = μ ↔ a = μ.optionElim (d - μ.degree) :=
      ⟨fun eq ↦ by rw [← eq, Finsupp.optionElim_sub_degree_some weight_eq], fun eq ↦ by simp [eq]⟩
    simp only [dehomogenize_monomial, coeff_monomial, same]
theorem MvPolynomial.IsHomogeneous.dehomogenize_eq_zero_iff (hH : H.IsHomogeneous d) :
    dehomogenize H = 0 ↔ H = 0 := by
  refine ⟨fun zero ↦ by_contra fun ne ↦ ?_, fun zero ↦ by rw [zero, map_zero]⟩
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero ne
  rw [← Finsupp.optionElim_sub_degree_some (hH ha), ← hH.coeff_dehomogenize] at ha
  simp [zero] at ha
theorem MvPolynomial.algebraicIndependent_div_iff {L : Type*} [Field L] [Algebra R L] {y : Option τ → L}
    (hy : y none ≠ 0) : AlgebraicIndependent R (fun i ↦ y (some i) / y none) ↔
      ∀ ⦃H : MvPolynomial (Option τ) R⦄ ⦃d⦄, H.IsHomogeneous d → aeval y H = 0 → H = 0 := by
  rw [algebraicIndependent_iff]
  constructor
  · intro free H d form root
    exact form.dehomogenize_eq_zero_iff.1 (free _ (by simp [form.aeval_div_dehomogenize hy, root]))
  · intro free p root
    obtain ⟨H, form, rfl⟩ := exists_dehomogenize_eq (p := p) le_rfl
    rw [free form (by simpa [form.aeval_div_dehomogenize hy, hy] using root), map_zero]
end
end

-- Lib.Polynomial.Roots.Hensel
section
namespace Polynomial
variable {A k : Type*} [CommRing A] [Field k] {f : A[X]}
theorem exists_isRoot_add (I : Ideal A) [IsAdicComplete I A] {a c d : A} (small : c ∈ I)
    (dvd : f.derivative.eval a ∣ d) (value : f.eval a = d ^ 2 * c) : ∃ ε ∈ I, f.IsRoot (a + ε) := by
  set b := f.derivative.eval a
  obtain ⟨e, rfl⟩ := dvd
  obtain ⟨h, taylor⟩ : ∃ h : A[X], ∀ s,
      f.eval (a + b * c * s) = b ^ 2 * c * (e ^ 2 + s + c * h.eval s) := by
    obtain ⟨z, taylor⟩ := (f.map C).binomExpansion (C a) (C (b * c) * X)
    refine ⟨z * X ^ 2, fun s ↦ ?_⟩
    let y := b * c * s
    calc f.eval (a + y) = f.eval a + b * y + z.eval s * y ^ 2 := by
          simpa [eval_map, ← comp.eq_1] using congr(eval s $taylor)
      _ = _ := by simp [value, y]; ring
  let T (s : Unit → A) (i : Unit) := -e ^ 2 - c * h.eval (s i)
  have contracts (s s') (m : ℕ) (close : ∀ i, s' i - s i ∈ I ^ m) (i) :
      T s' i - T s i ∈ I ^ (m + 1) := by
    simpa [T, mul_sub, pow_succ'] using neg_mem <|
      Ideal.mul_mem_mul small (Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ h) (close i))
  obtain ⟨s, fixed⟩ := IsAdicComplete.exists_isFixedPt I contracts
  exact ⟨_, I.mul_mem_right _ (I.mul_mem_left b small),
    (taylor (s ())).trans (by linear_combination -b ^ 2 * c * congr($fixed ()))⟩
theorem exists_isRoot_lift {π : A →+* k} [IsAdicComplete (RingHom.ker π) A]
    (surjective : Function.Surjective π) {b : k} (root : (f.map π).IsRoot b)
    (simple : (f.map π).derivative.eval b ≠ 0) : ∃ α, f.IsRoot α ∧ π α = b := by
  have := (π.isLocalHom_iff_ker_le_jacobson surjective).2 (IsAdicComplete.le_jacobson _)
  obtain ⟨a, rfl⟩ := surjective b
  obtain ⟨ε, small, zero⟩ := f.exists_isRoot_add (RingHom.ker π) (a := a) (d := 1)
    (by simpa using root) (IsUnit.of_map π _ (by simpa using simple)).dvd (by simp)
  exact ⟨_, zero, by simpa using small⟩
theorem exists_padic_root {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℤ} (dvd : ↑p ∣ f.eval r)
    (simple : ¬ ↑p ∣ f.derivative.eval r) : ∃ z : ℚ_[p], aeval z f = 0 := by
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ ↑p ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨algebraMap ℤ_[p] _ z, by rw [aeval_algebraMap_apply, root, map_zero]⟩
end Polynomial
end

-- Lib.Polynomial.Derivative.Bivariate
section
open scoped Polynomial.Bivariate
section
namespace Polynomial.Bivariate
end Polynomial.Bivariate
open Polynomial Polynomial.Bivariate
variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]
noncomputable abbrev Polynomial.Bivariate.derivX : Derivation R R[X][Y] R[X][Y] := derivative'.onCoeffs
@[simp] theorem Polynomial.Bivariate.derivX_map_C (q : R[X]) : derivX (q.map C) = 0 := by
  ext n : 2
  simp
theorem Polynomial.Bivariate.derivative_derivX (G : R[X][Y]) :
    derivative (derivX G) = derivX (derivative G) := by
  ext n : 2
  simp [coeff_derivative, mul_comm]
theorem Polynomial.Bivariate.derivX_map (φ : R →+* S) (G : R[X][Y]) :
    derivX (G.map (mapRingHom φ)) = (derivX G).map (mapRingHom φ) :=
  AddMonoidAlgebra.ext (Finsupp.ext (by simp))
noncomputable abbrev Polynomial.Bivariate.partials : Fin 2 → Derivation R R[X][Y] R[X][Y] :=
  ![derivX, derivative'.restrictScalars R]
theorem Polynomial.Bivariate.coeff_equivMvPolynomial (G : R[X][Y]) (a : Fin 2 →₀ ℕ) :
    (equivMvPolynomial R G).coeff a = (G.coeff (a 1)).coeff (a 0) := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial i r =>
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs <;> simp [← C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff, eq_comm, *]
theorem Polynomial.Bivariate.equivMvPolynomial_map (φ : R →+* S) (G : R[X][Y]) :
    equivMvPolynomial S (G.map (mapRingHom φ)) = MvPolynomial.map φ (equivMvPolynomial R G) := by
  ext a
  simp [coeff_equivMvPolynomial, MvPolynomial.coeff_map]
theorem Polynomial.Bivariate.aeval_equivMvPolynomial (x y : A) (G : R[X][Y]) :
    MvPolynomial.aeval ![x, y] (equivMvPolynomial R G) = aevalAeval x y G :=
  have same : (MvPolynomial.aeval ![x, y]).comp (equivMvPolynomial R) = aevalAeval x y := by
    ext <;> simp
  congr($same G)
theorem Polynomial.Bivariate.degreeOf_one_equivMvPolynomial (G : R[X][Y]) :
    (equivMvPolynomial R G).degreeOf 1 = G.natDegree := by
  refine eq_of_forall_ge_iff fun n ↦ ?_
  rw [MvPolynomial.degreeOf_le_iff, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro le i lt
    ext j
    simpa [coeff_equivMvPolynomial, lt.not_ge] using le (.single 0 j + .single 1 i)
  · intro zero a mem
    by_contra! lt
    simp [coeff_equivMvPolynomial, zero _ lt] at mem
theorem Polynomial.Bivariate.eval_equivMvPolynomial (x y : R) (G : R[X][Y]) :
    MvPolynomial.eval ![x, y] (equivMvPolynomial R G) = G.evalEval x y := by
  rw [← coe_aevalAeval_eq_evalEval, ← aeval_equivMvPolynomial, MvPolynomial.aeval_eq_eval]
theorem Polynomial.Bivariate.aevalAeval_map_algebraMap [Algebra R S] [Algebra S A] [IsScalarTower R S A] (x y : A)
    (G : R[X][Y]) :
    aevalAeval x y (G.map (mapRingHom (algebraMap R S))) = aevalAeval x y G := by
  simp only [← aeval_equivMvPolynomial, equivMvPolynomial_map, MvPolynomial.aeval_map_algebraMap]
theorem Polynomial.Bivariate.aevalAeval_eq_eval₂ (x y : A) (G : R[X][Y]) :
    aevalAeval x y G = G.eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom y := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, eval₂_add, hP, hQ]
  | monomial n p => simp [← C_mul_X_pow_eq_monomial]
theorem Derivation.map_aevalAeval (δ : Derivation R A A) (x y : A) (p : R[X][Y]) :
    δ (aevalAeval x y p) =
      aevalAeval x y (derivX p) * δ x + aevalAeval x y (derivative p) * δ y := by
  simpa only [Fin.sum_univ_two, pderiv_zero_equivMvPolynomial, pderiv_one_equivMvPolynomial,
    aeval_equivMvPolynomial] using! δ.map_aeval_eq_sum_pderiv ![x, y] (equivMvPolynomial R p)
end
end

-- Lib.NumberField.Place.Basic
section
open Module Function Real IsDedekindDomain
theorem AbsoluteValue.det_le_exp {K ι : Type*} [Field K] (w : AbsoluteValue K ℝ) [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {a b : ι → ℝ} (hA : ∀ i j, w (A i j) ≤ exp (a i + b j)) :
    w A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * log (Fintype.card ι).factorial) := by
  grw [w.apply_det_le (by simpa only [exp_add] using hA), ← exp_sum, ← exp_sum, ← exp_add,
    exp_add _ (_ * _), exp_nat_mul, ← le_exp_log, mul_comm]
section
namespace NumberField
end NumberField
open NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
section
namespace NumberField.Place
end NumberField.Place
open NumberField.Place
noncomputable def NumberField.Place.localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ
noncomputable def NumberField.Place.valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)
theorem NumberField.Place.valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)
theorem NumberField.Place.valueGroupStep_nonneg : ∀ w : Place K, 0 ≤ w.valueGroupStep
  | infinite _ => le_rfl
  | finite v => (valueGroupStep_finite_pos v).le
protected noncomputable def NumberField.Place.abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))
noncomputable abbrev NumberField.Place.arch (w : Place K) : ℕ := w.abs.arch
@[simp] theorem NumberField.Place.arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 :=
  AbsoluteValue.arch_eq_one (v.map_natCast 2)
@[simp] theorem NumberField.Place.arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 :=
  ite_eq_left (v.isNonarchimedean_adicAbv _)
@[simp] theorem NumberField.Place.valueGroupStep_infinite (v : InfinitePlace K) :
    (infinite v).valueGroupStep = 0 := rfl
@[simp] theorem NumberField.Place.abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl
@[simp] theorem NumberField.Place.under_infinite (v : InfinitePlace L) :
    (infinite v).under K = infinite (v.comap (algebraMap K L)) := rfl
@[simp] theorem NumberField.Place.under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl
theorem NumberField.Place.under_self (w : Place K) : w.under K = w := by
  cases w <;> rfl
@[simp] theorem NumberField.Place.arch_under (w : Place L) : (w.under K).arch = w.arch := by
  cases w <;> simp
theorem NumberField.Place.localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)
theorem NumberField.Place.valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.p_under,
    (w.under (𝓞 K)).asIdeal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal, Nat.cast_mul]
  field_simp
theorem NumberField.Place.valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.p := by
  rw [valueGroupStep_under]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos _).ne')
theorem NumberField.Place.localDegree_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).localDegree * (finite v).valueGroupStep = v.logNorm := by
  rw [localDegree, Nat.cast_mul, mul_right_comm, ← valueGroupStep_under, valueGroupStep_under_rat,
    v.logNorm_eq_inertiaDeg_mul, mul_comm]
variable (K) in
theorem NumberField.Place.valueGroupStep_le_valueGroupStep_under (w : Place L) :
    w.valueGroupStep ≤ (w.under K).valueGroupStep := by
  cases w with
  | infinite v => exact valueGroupStep_nonneg _
  | finite v =>
    rw [valueGroupStep_under]
    exact le_mul_of_one_le_left (valueGroupStep_nonneg _)
      (mod_cast v.asIdeal.ramificationIdx_pos (𝓞 K))
section Finite
variable (v : HeightOneSpectrum (𝓞 K))
theorem NumberField.Place.isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _
theorem IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply hb.ne_bot (by simpa using hx))
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]
theorem NumberField.Place.abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) :=
  (v.adicAbv_eq_exp _ hx).trans (have eqStep1 := log_exp _; congr(exp (-(_ * ($eqStep1)))))
theorem NumberField.Place.log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]
theorem NumberField.Place.abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le
theorem NumberField.Place.abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)
theorem NumberField.Place.abs_finite_lt_one_iff {x : K} : (finite v).abs x < 1 ↔ v.valuation K x < 1 := by
  simpa using (abs_finite_le_iff v (x := 1) (y := x)).not
theorem NumberField.Place.abs_finite_eq_one_iff {x : K} : (finite v).abs x = 1 ↔ v.valuation K x = 1 := by
  simp only [eq_iff_le_not_lt, abs_finite_le_one_iff, abs_finite_lt_one_iff]
theorem NumberField.Place.abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  obtain ⟨y, ne, ord_eq⟩ := v.exists_ord_eq K (-n)
  simpa [abs_finite_eq_exp v ne, v.valuation_eq_exp_neg_ord ne, ord_eq] using
    abs_finite_le_iff v (y := y)
theorem NumberField.Place.abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))
noncomputable def NumberField.Place.valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep
variable (w : Place K) {a b : ℝ}
@[simp] theorem NumberField.Place.log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]
@[simp] theorem NumberField.Place.log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i, attained⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simp [← attained]
@[simp] theorem NumberField.Place.valueGroupStep_mem : w.valueGroupStep ∈ w.valueGroup := by
  cases w <;> simp [valueGroup]
@[simp] theorem NumberField.Place.arch_mul_mem (t : ℝ) : w.arch * t ∈ w.valueGroup := by cases w <;> simp [valueGroup]
theorem NumberField.Place.natCast_mul_mem (ha : a ∈ w.valueGroup) (n : ℕ) : n * a ∈ w.valueGroup := by
  simpa using nsmul_mem ha n
theorem NumberField.Place.le_sub_valueGroupStep (ha : a ∈ w.valueGroup) (hb : b ∈ w.valueGroup) (lt : a < b) :
    a ≤ b - w.valueGroupStep := by
  obtain w | v := w
  · simpa using lt.le
  obtain ⟨⟨m, rfl⟩, n, rfl⟩ := And.intro ha hb
  have pos := valueGroupStep_finite_pos v
  simpa [← sub_one_mul, pos, le_sub_iff_add_le] using mod_cast (zsmul_lt_zsmul_iff_left pos).1 lt
theorem NumberField.Place.valueGroupStep_le (ha : a ∈ w.valueGroup) (pos : 0 < a) : w.valueGroupStep ≤ a :=
  sub_nonneg.1 (w.le_sub_valueGroupStep (zero_mem _) ha pos)
theorem NumberField.Place.valueGroupStep_le_abs_log {x : K} (hx : x ≠ 0) (ne : w.abs x ≠ 1) :
    w.valueGroupStep ≤ |log (w.abs x)| :=
  w.valueGroupStep_le (by simp) (abs_pos.2 (log_ne_zero_of_pos_of_ne_one (w.abs.pos hx) ne))
theorem NumberField.Place.abs_le_exp_sub_valueGroupStep {x : K} (ha : a ∈ w.valueGroup) (lt : w.abs x < exp a) :
    w.abs x ≤ exp (a - w.valueGroupStep) := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [exp_nonneg]
  rw [← log_lt_iff_lt_exp (w.abs.pos ne)] at lt
  exact le_exp_of_log_le (w.le_sub_valueGroupStep (w.log_abs_mem x) ha lt)
theorem NumberField.Place.abs_le_exp_neg_valueGroupStep {x : K} (lt : w.abs x < 1) :
    w.abs x ≤ exp (-w.valueGroupStep) := by
  simpa using w.abs_le_exp_sub_valueGroupStep (zero_mem _) (by simpa)
theorem NumberField.Place.valuation_le_one_of_abs_lt {c : K} (lt : (finite v).abs c < exp (finite v).valueGroupStep) :
    v.valuation K c ≤ 1 := by
  simpa [abs_finite_le_one_iff] using abs_le_exp_sub_valueGroupStep _ (valueGroupStep_mem _) lt
theorem NumberField.Place.exists_ball_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : K, ∀ u, w.abs (u - c) ≤ exp (-y - 2 * (w.valueGroupStep + w.arch)) →
      u ≠ 0 ∧ -log (w.abs u) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  obtain w | v := w
  ·
    have room : exp (-y - 1) + exp (-y - 2) < exp (-y) - exp (-y - 2) := by
      simp only [exp_sub, show exp 2 = exp 1 ^ 2 by simp]
      field_simp
      nlinarith [exp_one_gt_two]
    obtain ⟨c, lower, upper⟩ := exists_rat_btwn room
    have abs_c : w c = c := by
      rw [w.map_ratCast, ← Rat.norm_cast_real, norm_of_nonneg (lower.le.trans' (by positivity))]
    refine ⟨c, fun u near ↦ ?_⟩
    have close : |w u - w c| ≤ exp (-y - 2) :=
      (w.1.abs_abv_sub_le_abv_sub u c).trans (by simpa using! near)
    have pos : 0 < w u := by grind [exp_pos (-y - 1)]
    have mem : -log (w u) - y ∈ Set.Ioc 0 1 := by
      grind [log_lt_iff_lt_exp (y := -y) pos, le_log_iff_exp_le (x := -y - 1) pos]
    simpa using And.intro (InfinitePlace.pos_iff.1 pos) mem
  ·
    obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ioc (valueGroupStep_finite_pos v) (-y) 0).exists
    obtain ⟨c, ne, rfl⟩ := v.exists_ord_eq K m
    refine ⟨c, fun u near ↦ ?_⟩
    have lt : (finite v).abs (u - c) < (finite v).abs c := by
      grw [near, ← lt_log_iff_exp_lt ((finite v).abs.pos ne), log_abs_finite]
      grind [valueGroupStep_finite_pos v, arch_finite]
    have eq : (finite v).abs u = (finite v).abs c := by
      simpa using (isNonarchimedean_abs_finite v).add_eq_right_of_lt (by simp) lt
    exact ⟨fun zero ↦ by simpa [zero, ne] using eq.symm,
      by simpa [eq, log_abs_finite v c, neg_add_eq_sub] using hm⟩
theorem NumberField.Place.exists_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : Kˣ, -log (w.abs c) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) :=
  have ⟨c, ball⟩ := w.exists_ball_neg_log_abs_sub_mem_Ioc y
  have ⟨ne, order⟩ := ball c (by simp [exp_nonneg])
  ⟨.mk0 c ne, order⟩
theorem NumberField.Place.abs_finite_p : (finite v).abs v.p = (v.p : ℝ)⁻¹ := by
  have prime := v.prime_p
  rw [abs_finite_eq_exp v (mod_cast prime.ne_zero), v.ord_p, Int.cast_natCast,
    ← valueGroupStep_under, valueGroupStep_under_rat, exp_neg, exp_log (mod_cast prime.pos)]
theorem NumberField.Place.abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  calc (finite v).abs x ^ (finite v).localDegree = exp (-(v.ord x * v.logNorm)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, ← localDegree_mul_valueGroupStep]
        ring_nf
    _ = FinitePlace.mk v x := ((FinitePlace.norm_embedding v x).trans (v.adicAbv_eq_exp _ hx)).symm
end Finite
theorem NumberField.Place.isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe
@[simp] theorem NumberField.Place.abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf
end
end
end

-- Lib.NumberField.Galois.Complex
section
open Complex Module
noncomputable section
theorem RingEquiv.exists_pow_mem_fixingSubgroup (g : ℂ ≃+* ℂ) (k : IntermediateField ℚ ℂ)
    [NumberField k] : ∃ n > 0, g ^ n ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) := by
  obtain ⟨n, pos, -, fixes⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (k.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ) ▸ finrank_pos.ne') g
  exact ⟨n, pos, fixes⟩
section FiniteIndex
open IntermediateField
variable {k : Type*} [Field k] [Algebra k ℂ] (H : Subgroup (ℂ ≃ₐ[k] ℂ)) [H.FiniteIndex]
instance : FiniteDimensional k (fixedField H) := finiteDimensional_fixedPoints H
instance IntermediateField.isGalois_fixedField_of_finiteIndex [H.Normal] :
    IsGalois k (fixedField H) := by
  refine .of_fixedField_eq_bot k _ (eq_bot_iff.2 fun x fixed => ?_)
  obtain ⟨a, ha⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := k) (a := x.val) fun σ =>
    congrArg Subtype.val <| fixed
      ⟨MulSemiringAction.toAlgEquiv k (FixedPoints.subalgebra k ℂ H) (σ : Gal(ℂ/k) ⧸ H), trivial⟩
  exact ⟨a, Subtype.ext ha⟩
end FiniteIndex
namespace ProfiniteInt
variable {N : ℕ} [NeZero N] {ζ : ℂ}
def cyclotomic : (ℂ ≃+* ℂ) →* ProfiniteInt :=
  MonoidHom.pi fun l : Nat.Primes ↦ (Units.coeHom ℤ_[l]).comp (cyclotomicCharacter ℂ l)
theorem map_eq_pow_cyclotomic (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ (reduce N (cyclotomic σ)).val := by
  obtain ⟨m, map_eq⟩ : ∃ m : ℕ, ∀ t ∈ rootsOfUnity N ℂ, σ t = t ^ m :=
    ⟨_, fun _ ↦ modularCyclotomicCharacter.spec ℂ (card_rootsOfUnity N) σ⟩
  have spec {q} (dvd : q ∣ N) : ∀ t ∈ rootsOfUnity q ℂ, σ t = t ^ (m : ZMod q).val := fun t ht ↦ by
    rw [map_eq t (rootsOfUnity_le_of_dvd dvd ht), ZMod.val_natCast,
      ← pow_eq_pow_mod m ((mem_rootsOfUnity' q t).1 ht)]
  have congr : reduce N (cyclotomic σ) = reduce N m := reduce_eq_iff_forall.2 fun l ↦ by
    rw [Pi.natCast_apply, map_natCast,
      modularCyclotomicCharacter.unique _ _ σ (spec (Nat.ordProj_dvd N l))]
    exact cyclotomicCharacter.toZModPow _ σ
  rw [congr, map_natCast]
  exact spec dvd_rfl _ (rootsOfUnity.mkOfPowEq ζ hζ).2
theorem map_zpow_eq_zpow_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) (a a' : ℤ) :
    σ (ζ ^ a) = ζ ^ a' ↔ reduce N (cyclotomic σ) * a = a' := by
  have ne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne N)
  have quotient : σ (ζ ^ a) / ζ ^ a' = ζ ^ ((reduce N (cyclotomic σ)).val * a - a') := by
    rw [map_zpow₀, map_eq_pow_cyclotomic σ hζ.pow_eq_one, zpow_sub₀ ne, zpow_mul, zpow_natCast]
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ ne), quotient, hζ.zpow_eq_one_iff_dvd]
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]
theorem reduce_cyclotomic_eq_one_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) :
    reduce N (cyclotomic σ) = 1 ↔ σ ζ = ζ := by
  simpa using (map_zpow_eq_zpow_iff hζ 1 1).symm
theorem cyclotomic_starRingAut : cyclotomic starRingAut = -1 := ext_reduce fun N _ ↦ by
  have hζ := isPrimitiveRoot_exp N (NeZero.ne N)
  simpa [inv_eq_conj (hζ.norm'_eq_one (NeZero.ne N))] using
    map_zpow_eq_zpow_iff (σ := starRingAut) hζ 1 (-1)
theorem isUnit_cyclotomic (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomic σ) :=
  (Group.isUnit σ).map cyclotomic
open Complex Real in
theorem exists_map_exp_eq (σ : ℂ ≃+* ℂ) {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ t : ℕ, ∀ i, σ (cexp (2 * π * I * a i)) = cexp (2 * π * I * (t * a i)) := by
  let N := ∏ i, (a i).den
  have : NeZero N := ⟨by positivity⟩
  have order (i) : cexp (2 * π * I * a i) ^ N = 1 :=
    ((isPrimitiveRoot_exp_rat _).pow_eq_one_iff_dvd N).2 (Finset.dvd_prod_of_mem _ (by simp))
  exact ⟨_, fun i => by
    rw [map_eq_pow_cyclotomic σ (order i), ← Complex.exp_nat_mul, mul_left_comm]⟩
theorem map_zpow_of_reduce_cyclotomic_mul_eq (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) {a a' : ℤ}
    (congr : reduce N (cyclotomic σ) * a = a') : σ (ζ ^ a) = ζ ^ a' := by
  have root := isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨i, -, rfl⟩ := root.eq_pow_of_pow_eq_one hζ
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, map_zpow_eq_zpow_iff root]
  simp [← congr, mul_left_comm]
end ProfiniteInt
end
end

-- Lib.Valuation.NormedField
section
open IsLocalRing IsUltrametricDist Polynomial
namespace NormedField
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}
variable (Ω) in
noncomputable abbrev unitBall : ValuationSubring Ω :=
  (valuation (K := Ω)).valuationSubring
theorem isAdicComplete_span [CompleteSpace Ω] {π : unitBall Ω} (lt : ‖π‖ < 1) :
    IsAdicComplete (Ideal.span {π}) (unitBall Ω) := by
  obtain rfl | ne := eq_or_ne π 0
  · simpa using IsAdicComplete.bot _
  have pos : 0 < ‖π‖ := by simpa
  have ball (n : ℕ) : ↑(Ideal.span {π} ^ n) = Metric.closedBall (0 : unitBall Ω) (‖π‖ ^ n) := by
    simp [Ideal.span_singleton_pow, Set.ext_iff, ← NNReal.coe_le_coe,
      (Valuation.valuationSubring.integers _).coe_span_singleton_eq_setOfPred_le_v_algebraMap]
  have adic : IsAdic (Ideal.span {π}) := by
    refine isAdic_iff.2 ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
    · simpa only [ball] using isOpen_closedBall _ (pow_pos pos n).ne'
    · simpa [ball] using (Metric.nhds_basis_closedBall_pow pos lt).mem_iff.1 hs
  exact adic.isAdicComplete_iff.2
    ⟨(isClosed_le continuous_nnNorm continuous_const).completeSpace_coe, inferInstance⟩
theorem residue_eq_zero_iff (a : unitBall Ω) : residue (unitBall Ω) a = 0 ↔ ‖(a : Ω)‖ < 1 :=
  valuation.residue_eq_zero_iff_lt_one a
theorem residue_eq_residue_iff (a b : unitBall Ω) :
    residue (unitBall Ω) a = residue (unitBall Ω) b ↔ ‖(a : Ω) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  rfl
theorem residue_ne_zero_iff (a : unitBall Ω) : residue (unitBall Ω) a ≠ 0 ↔ ‖(a : Ω)‖ = 1 :=
  (residue_eq_zero_iff a).not.trans (not_lt.trans (LE.le.ge_iff_eq (a := ‖(a : Ω)‖) a.2))
theorem exists_pow_eq_and_residue_eq {K : Type*} [Field K] [Algebra K Ω] [IsAlgClosed K]
    {a : K} (ha : ‖algebraMap K Ω a‖ ≤ 1) (hn : 0 < n)
    {r : ResidueField (unitBall Ω)} (hr : r ^ n = residue _ ⟨_, ha⟩) :
    ∃ ρ, ρ ^ n = a ∧ ∃ h : ‖algebraMap K Ω ρ‖ ≤ 1, residue _ ⟨_, h⟩ = r := by
  let W := (unitBall Ω).comap (algebraMap K Ω)
  let φ := (residue _).comp ((algebraMap K Ω).restrict W (unitBall Ω) fun _ mem ↦ mem)
  obtain ⟨ρ, root, reduces : φ ρ = r⟩ := W.exists_isRoot_map_eq (monic_X_pow_sub_C ⟨a, ha⟩ hn.ne') φ
    (by simpa [sub_eq_zero] using! hr)
  exact ⟨ρ, by simpa [sub_eq_zero, Subtype.ext_iff] using root, ρ.2, reduces⟩
end NormedField
end

-- Lib.Circuit.Basic
section
open Finset Classical
open Fintype (card)
namespace Circuit
variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] {ℓ n : ℕ}
inductive Computes (G : Finset (α → Bits n)) : (α → Bool) → Prop
  | const (b : Bool) : Computes G fun _ => b
  | input (p : BitIndex α) : Computes G fun x => code x p
  | gate {w : α → Bits n} (mem : w ∈ G) (reads : ∀ i, Computes G fun x => w x i)
      (F : Bits n → Bool) : Computes G fun x => F (w x)
theorem Computes.comp {F : Finset (β → Bits n)} {K : Finset (α → Bits n)} {g : α → β} {u}
    (hu : Computes F u) (inputs : ∀ p, Computes K fun x => code (g x) p)
    (gates : ∀ w ∈ F, w ∘ g ∈ K) : Computes K fun x => u (g x) := by
  induction hu with
  | const b => exact .const b
  | input p => exact inputs p
  | gate mem _ Φ ih => exact .gate (gates _ mem) ih Φ
theorem Computes.mono {G H : Finset (α → Bits n)} {u : α → Bool} (hu : Computes G u)
    (sub : G ⊆ H) : Computes H u :=
  hu.comp (g := id) .input sub
theorem Computes.paddedCode {G : Finset (α → Bits n)} {m} (i) :
    Computes G fun x => paddedCode m x i := by
  unfold Circuit.paddedCode
  split_ifs
  · exact .input _
  · exact .const false
variable (n) in
def HasCircuitOfSize (m : ℕ) (g : α → β) : Prop :=
  ∃ G : Finset (α → Bits n), #G ≤ m ∧ ∀ p, Computes G fun x => code (g x) p
namespace HasCircuitOfSize
variable {k m : ℕ}
theorem mono {g : α → β} (h : HasCircuitOfSize n k g) (le : k ≤ m) : HasCircuitOfSize n m g :=
  h.imp fun _ => .imp_left le.trans'
theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => f (g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F.image (· ∘ g) ∪ G, by grw [card_union_le, card_image_le, F_le, G_le], fun p => ?_⟩
  exact (hF p).comp (fun q => (hG q).mono subset_union_right)
    fun _ mem => mem_union_left _ (mem_image_of_mem _ mem)
theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => (f x, g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F ∪ G, by grw [card_union_le, F_le, G_le], ?_⟩
  rintro (p | p)
  · exact (hF p).mono subset_union_left
  · exact (hG p).mono subset_union_right
end HasCircuitOfSize
variable [Fintype J] {σ : GrowthScale} {s : ℕ}
variable (ℓ σ s) in
def HasCircuitOfLevel (g : α → β) : Prop := HasCircuitOfSize (ℓ + 8) (σ s) g
namespace HasCircuitOfLevel
theorem mono {g : α → β} (h : HasCircuitOfLevel ℓ σ s g) ⦃t⦄ (le : s ≤ t) :
    HasCircuitOfLevel ℓ σ t g :=
  HasCircuitOfSize.mono h (σ.mono le)
theorem congr {f g : α → β} (h : HasCircuitOfLevel ℓ σ s g)
    (e : ∀ x, f x = g x) : HasCircuitOfLevel ℓ σ s f := by rwa [funext e]
theorem id : HasCircuitOfLevel ℓ σ s fun x : α => x := ⟨∅, by simp, .input⟩
theorem const (b : β) : HasCircuitOfLevel ℓ σ s fun _ : α => b :=
  ⟨∅, by simp, fun _ => .const _⟩
theorem paddedCode : HasCircuitOfLevel ℓ σ s (paddedCode n : α → _) :=
  ⟨∅, by simp, fun p => .paddedCode p.1⟩
theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => f (g x) :=
  (HasCircuitOfSize.comp hf hg).mono (σ.add_le le_rfl le_rfl)
theorem comp_fst {f : α → γ} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun z : α × β => f z.1 :=
  HasCircuitOfSize.comp (m := 0) h ⟨∅, le_rfl, fun p => .input (α := α × β) (Sum.inl p)⟩
theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => (f x, g x) :=
  (HasCircuitOfSize.prodMk hf hg).mono (σ.add_le le_rfl le_rfl)
theorem copy {f : γ → α} {g : γ → β} (h : HasCircuitOfLevel ℓ σ s f) (r : BitIndex β → BitIndex α)
    (hr : ∀ x p, code (f x) (r p) = code (g x) p := by exact fun _ _ => rfl) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨G, few, computes⟩ := h
  exact ⟨G, few, fun p => by simpa only [hr] using computes (r p)⟩
theorem fst {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).1 := h.copy .inl
theorem snd {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).2 := h.copy .inr
theorem apply (j : J) : HasCircuitOfLevel ℓ σ s fun x : J → α => x j := id.copy (j, ·)
theorem pi {f : γ → J → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun x => f x j)
    (few : card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) fun x j => f x j := by
  choose G G_le hG using h
  refine ⟨univ.biUnion G, ?_, fun (j, p) => (hG j p).mono (subset_biUnion_of_mem G (mem_univ j))⟩
  exact (card_biUnion_le_card_mul _ _ _ fun j _ => G_le j).trans (σ.mul_le few le_rfl)
theorem of_bits {g : α → β} (h : ∀ p, HasCircuitOfLevel ℓ σ s fun x => code (g x) p)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) g :=
  (pi h (by simpa)).copy (·, ())
omit [Fintype J] in
theorem foldr {f : γ → J → α → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 j z.2)
    (a : α) (l : List J) (short : l.length ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 1) fun x => l.foldr (f x) a := by
  have steps (l : List J) :
      HasCircuitOfSize (ℓ + 8) (l.length * σ s) fun x => l.foldr (f x) a := by
    induction l with
    | nil => exact ⟨∅, by simp, fun p => .const (code a p)⟩
    | cons j l ih =>
      have input : HasCircuitOfSize (ℓ + 8) 0 fun x : γ => x := ⟨∅, le_rfl, .input⟩
      exact (HasCircuitOfSize.comp (h j) (input.prodMk ih)).mono (by simp [add_mul, add_comm])
  exact (steps l).mono (σ.mul_le short le_rfl)
theorem table (g : α → β) (few : size α ≤ ℓ + 8 := by simp; try omega) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨F, rfl⟩ := (paddedCode_injective few).surjective_comp_right g
  exact ⟨{Circuit.paddedCode _}, σ.one_le s,
    fun p => .gate (mem_singleton_self _) .paddedCode fun w => code (F w) p⟩
end HasCircuitOfLevel
end Circuit
end

-- Lib.Polynomial.Multivariate.TaylorMatrix
alias Up0643_funext := funext
section
open Finset Matrix
variable {A ι : Type*} [CommRing A] [Fintype ι] {d : ℕ}
def taylorMatrix (g : ι → A) : Matrix (ι → Fin d) (ι → Fin d) A :=
  fun e e' : ι → Fin d => ∏ i, (e' i : ℕ).choose (e i) * g i ^ (e' i - e i : ℕ)
variable (g : ι → A) {e e' : ι → Fin d}
@[simp] theorem taylorMatrix_self : taylorMatrix g e e = 1 := by simp [taylorMatrix]
theorem le_of_taylorMatrix_ne_zero (ne : taylorMatrix g e e' ≠ 0) : e ≤ e' := fun i =>
  not_lt.1 fun lt => ne (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt lt]))
theorem det_submatrix_taylorMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ ↪ ι → Fin d) :
    ((taylorMatrix g).submatrix i i).det = 1 := by
  simpa using det_eq_prod_diag_of_triangular (t := (taylorMatrix g).submatrix i i)
    (OrderDual.toDual ∘ i) fun _ _ ne =>
      (le_of_taylorMatrix_ne_zero g ne).eq_or_lt.imp_left (i.injective ·)
namespace MvPolynomial
noncomputable def boxExponent : (ι → Fin d) ↪ ι →₀ ℕ where
  toFun e := Finsupp.equivFunOnFinite.symm (Fin.val ∘ e)
  inj' _ _ eq := Up0643_funext fun i => Fin.ext (by simpa using congr($eq i))
@[simp] theorem boxExponent_apply (i : ι) : boxExponent e i = e i := rfl
theorem taylor_monomial_boxExponent [DecidableEq ι] (e' : ι → Fin d) :
    taylor g (monomial (boxExponent e') 1) =
      ∑ e, taylorMatrix g e e' • monomial (boxExponent e) 1 := by
  have factor (i) (n : Fin d) : (X i + C (g i)) ^ n.1 =
      ∑ k : Fin d, (n.1.choose k * g i ^ (n - k : ℕ)) • X i ^ k.1 := by
    rw [add_pow, sum_subset (range_mono n.2) (by simp +contextual [Nat.choose_eq_zero_of_lt]),
      sum_range]
    simp [smul_eq_C_mul, mul_comm, mul_left_comm]
  simp [factor, prod_univ_sum, taylorMatrix, monomial_eq, smul_eq_C_mul, prod_mul_distrib]
theorem coeff_taylor_boxExponent [DecidableEq ι] {P : MvPolynomial ι A} (hP : P.totalDegree < d)
    (e : ι → Fin d) :
    (taylor g P).coeff (boxExponent e) =
      (taylorMatrix g *ᵥ fun e' => P.coeff (boxExponent e')) e := by
  have mem : P ∈ restrictSupport A (.range (boxExponent (d := d))) := fun μ mem =>
    have lt (i) : μ i < d := (μ.le_degree i).trans_lt ((le_totalDegree mem).trans_lt hP)
    ⟨fun i => ⟨μ i, lt i⟩, by ext; rfl⟩
  rw [restrictSupport_eq_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨c, rfl⟩ := mem
  simp [taylor_monomial_boxExponent, mulVec, dotProduct, mul_comm]
end MvPolynomial
end

-- New.Model.Gaussian.Profile.Basic
section
open Finset
open scoped NNReal
noncomputable section
namespace Discrete
variable {I : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}
def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict
theorem sitePartition_iff {s : Set Site} : sitePartition s ω ω' ↔ ∀ n ∈ s, ω n = ω' n :=
  Set.domRestrict_eq_iff
theorem sitePartition_compl_apply {g} (hg : g ∈ localPermsOn I) :
    sitePartition Iᶜ (g ω) (g ω') ↔ sitePartition Iᶜ ω ω' := by
  simp +contextual [sitePartition_iff, apply_eq_of_mem_localPermsOn hg]
def siteVariance (ξ : Site →₀ ℝ) : ℝ := ξ.sum fun n t => t ^ 2 * Real.log n.1
theorem siteVariance_nonneg : 0 ≤ siteVariance ξ := sum_nonneg fun _ _ => by positivity
@[simp] theorem siteVariance_smul (c : ℝ) : siteVariance (c • ξ) = c ^ 2 * siteVariance ξ := by
  simp [siteVariance, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_pow, mul_assoc]
@[simp] theorem siteVariance_neg : siteVariance (-ξ) = siteVariance ξ := by
  simpa using siteVariance_smul (ξ := ξ) (-1)
structure PartitionProfile where
  partitionAt : ℝ → Setoid SampleSpace
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ),
    partitionAt = fun t => (sitePartition {n | t ≤ ξ n}).comap g⁻¹.1
theorem PartitionProfile.ext  {x y : PartitionProfile}
    (hp0 : x.partitionAt = y.partitionAt) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩
namespace PartitionProfile
def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩
theorem ofCoeffs_iff : ofCoeffs ξ t ω ω' ↔ ∀ n, t ≤ ξ n → ω n = ω' n := sitePartition_iff
instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨fun t => (x t).comap g⁻¹.1,
    have ⟨k, ξ, known⟩ := x.exists_coeffs
    ⟨g * k, ξ, known ▸ rfl⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
theorem exists_eq (x : PartitionProfile) : ∃ (g : LocalPerm) (ξ : _), g • ofCoeffs ξ = x :=
  x.exists_coeffs.imp fun _ => .imp fun _ known => .symm (PartitionProfile.ext known)
theorem eq_of_forall (x : PartitionProfile) (h : ∀ t, x t ω ω') : ω = ω' := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  exact g.1.symm.injective (funext fun n => ofCoeffs_iff.1 (h (ξ n)) n le_rfl)
theorem smul_iff {x : PartitionProfile} : (g • x) t ω ω' ↔ x t (g⁻¹.1 ω) (g⁻¹.1 ω') := .rfl
theorem ofCoeffs_iff_of_subset (inside : ξ.support ⊆ I) : ofCoeffs ξ t ω ω' ↔
    (∀ n : I, t ≤ ξ n → pattern I ω n = pattern I ω' n) ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp only [ofCoeffs_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff, mem_coe]
  grind
theorem eventually_exists_rel_pattern (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∃ r : ℝ → Pattern I → Pattern I → Prop, ∀ t ω ω',
      x t ω ω' ↔ r t (pattern I ω) (pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  filter_upwards [g⁻¹.eventually_mem_localPermsOn, Filter.eventually_ge_atTop ξ.support]
    with I hg inside
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  refine ⟨fun t v w => ∀ n : I, t ≤ ξ n → e v n = e w n, fun t ω ω' => ?_⟩
  rw [smul_iff, ofCoeffs_iff_of_subset inside, he, he, sitePartition_compl_apply hg]
abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)
theorem block_neg (I : Finset Site) : block (-1) I = ofCoeffs (-.indicator I fun _ _ => 1) :=
  congrArg ofCoeffs (by ext; grind [Finsupp.neg_apply, Finsupp.indicator_apply])
theorem block_iff {c : ℝ} : block c I t ω ω' ↔
    (t ≤ c → pattern I ω = pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp [ofCoeffs_iff_of_subset (Finsupp.support_indicator_subset ..), funext_iff,
    forall_comm (α := t ≤ c), Finsupp.indicator_apply, -Subtype.forall]
theorem smul_block (hg : g.1 ∈ localPermsOn I) (c : ℝ) : g • block c I = block c I := by
  replace hg : g⁻¹.1 ∈ localPermsOn I := inv_mem hg
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  apply PartitionProfile.ext
  ext
  rw [smul_iff, block_iff, block_iff, he, he, e.apply_eq_iff_eq, sitePartition_compl_apply hg]
theorem smul_block_one (hg : g • pattern I = pattern I) : g • block 1 I = block 1 I := by
  have compares {t ω ω'} :
      block 1 I t ω ω' ↔ (t ≤ 1 → pattern I ω = pattern I ω') ∧ (t ≤ 0 → ω = ω') := by
    simp only [block_iff, funext_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff]
    grind
  have fixed (ω) : pattern I (g⁻¹.1 ω) = pattern I ω := congrFun hg ω
  apply PartitionProfile.ext
  ext
  rw [smul_iff, compares, compares, fixed, fixed, g⁻¹.1.apply_eq_iff_eq]
theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by
  ext ω ω'
  simp only [Setoid.iInf_iff, sitePartition_iff]
  exact ⟨fun h n le => h (ξ n) le n (le_refl (ξ n)),
    fun h s le n later => h n (le.trans (mul_le_mul_of_nonneg_left later c.2))⟩
instance : Zero PartitionProfile := ⟨ofCoeffs 0⟩
instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, Setoid.comap_iInf]⟩⟩
theorem ofCoeffs_zero : ofCoeffs 0 = 0 := rfl
theorem zero_iff : (0 : PartitionProfile) t ω ω' ↔ (t ≤ 0 → ω = ω') :=
  ofCoeffs_iff.trans (by simp [funext_iff, forall_comm (β := t ≤ 0)])
theorem ofCoeffs_smul (c : ℝ≥0) (ξ) : ofCoeffs (c • ξ) = c • ofCoeffs ξ :=
  PartitionProfile.ext (funext fun t => (iInf_dilate c ξ t).symm)
protected theorem smul_zero (g : LocalPerm) : g • (0 : PartitionProfile) = 0 := by
  apply PartitionProfile.ext
  ext
  exact zero_iff.trans (by simp [zero_iff])
theorem localPerm_nnreal_smul_comm (g : LocalPerm) (c : ℝ≥0) (x : PartitionProfile) :
    g • c • x = c • g • x := by
  apply PartitionProfile.ext
  funext _
  exact (Setoid.comap_iInf ..).trans (iInf_congr fun _ => Setoid.comap_iInf ..)
theorem nnreal_smul_smul_ofCoeffs (c : ℝ≥0) (g : LocalPerm) (ξ) :
    c • g • ofCoeffs ξ = g • ofCoeffs (c • ξ) := by
  rw [ofCoeffs_smul, localPerm_nnreal_smul_comm]
instance : MulActionWithZero ℝ≥0 PartitionProfile where
  one_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, one_smul]
  mul_smul _ _ x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    simp only [nnreal_smul_smul_ofCoeffs, mul_smul]
  smul_zero c := (ofCoeffs_smul c 0).symm.trans (congrArg _ (smul_zero c))
  zero_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, zero_smul, ofCoeffs_zero, PartitionProfile.smul_zero]
end PartitionProfile
end Discrete
end
end

-- Lib.Complex.Holomorphic.LeftInverse
section
open Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : E → F} {e : E}
  (hΦ : AnalyticAt ℂ Φ e) (immersion : Function.Injective (fderiv ℂ Φ e))
include hΦ immersion
theorem AnalyticAt.exists_leftInverse :
    ∃ Ψ : F → E, AnalyticAt ℂ Ψ (Φ e) ∧ ∀ᶠ x in 𝓝 e, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional immersion
  have strict : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) e :=
    (L.hasStrictFDerivAt.comp e hΦ.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext hL)
  have inverse := (strict.toOpenPartialHomeomorph _).analyticAt_symm'
    strict.mem_toOpenPartialHomeomorph_source ((L.analyticAt _).comp hΦ) strict.hasFDerivAt.fderiv
  exact ⟨_, inverse.comp (f := L) (L.analyticAt (Φ e)), strict.eventually_left_inverse⟩
theorem AnalyticAt.map_nhds_eq_of_injective (le : Module.finrank ℂ F ≤ Module.finrank ℂ E) :
    Filter.map Φ (𝓝 e) = 𝓝 (Φ e) :=
  have surjective : (fderiv ℂ Φ e).range = ⊤ := Submodule.eq_of_le_of_finrank_le le_top <|
    by simpa [LinearMap.finrank_range_of_inj immersion]
  hΦ.hasStrictFDerivAt.map_nhds_eq_of_surj surjective
end

-- Lib.Complex.RiemannDomain.Sheet
section
open Filter Metric Set Topology
namespace RiemannDomain
section Topology
variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] (p : RiemannDomain X E)
theorem continuous : Continuous p := p.isLocalHomeomorph.continuous
theorem isOpenMap : IsOpenMap p := p.isLocalHomeomorph.isOpenMap
@[simp] theorem sheet_apply_self (x : X) : p.sheet x (p x) = x :=
  p.isLocalHomeomorph.localInverseAt_apply_self
theorem mem_sheet_source (x : X) : p x ∈ (p.sheet x).source :=
  p.isLocalHomeomorph.apply_self_mem_localInverseAt_source
theorem mem_sheet_target (x : X) : x ∈ (p.sheet x).target :=
  p.isLocalHomeomorph.self_mem_localInverseAt_target
theorem sheet_source_mem_nhds (x : X) : (p.sheet x).source ∈ 𝓝 (p x) :=
  (p.sheet x).open_source.mem_nhds (p.mem_sheet_source x)
theorem apply_sheet {x : X} {ξ : E} (hξ : ξ ∈ (p.sheet x).source) : p (p.sheet x ξ) = ξ :=
  p.isLocalHomeomorph.apply_localInverseAt_of_mem hξ
theorem eventually_apply_sheet (x : X) : ∀ᶠ ξ in 𝓝 (p x), p (p.sheet x ξ) = ξ :=
  eventually_of_mem (p.sheet_source_mem_nhds x) fun _ ↦ p.apply_sheet
theorem eventually_sheet_apply (x : X) : ∀ᶠ y in 𝓝 x, p.sheet x (p y) = y := by
  simpa [sheet] using (p.sheet x).eventually_right_inverse (p.mem_sheet_target x)
theorem continuousAt_sheet (x : X) : ContinuousAt (p.sheet x) (p x) :=
  (p.sheet x).continuousAt (p.mem_sheet_source x)
theorem map_sheet_nhds (x : X) : Filter.map (p.sheet x) (𝓝 (p x)) = 𝓝 x := by
  simpa using (p.sheet x).map_nhds_eq (p.mem_sheet_source x)
theorem eventually_nhds_iff_eventually_sheet {P : X → Prop} {x : X} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∀ᶠ ξ in 𝓝 (p x), P (p.sheet x ξ) := by
  rw [← p.map_sheet_nhds, eventually_map]
theorem comp_sheet_congr {f g : X → F} {x : X} (h : f =ᶠ[𝓝 x] g) :
    f ∘ p.sheet x =ᶠ[𝓝 (p x)] g ∘ p.sheet x :=
  p.eventually_nhds_iff_eventually_sheet.1 h
theorem continuousAt_of_comp_sheet [TopologicalSpace F] {f : X → F} {x : X}
    (hf : ContinuousAt (f ∘ p.sheet x) (p x)) : ContinuousAt f x := by
  simpa [ContinuousAt, ← p.map_sheet_nhds x] using hf
theorem comp_comp_sheet (g : E → F) (x : X) : (g ∘ p) ∘ p.sheet x =ᶠ[𝓝 (p x)] g :=
  (p.eventually_apply_sheet x).mono fun _ hξ ↦ congrArg g hξ
noncomputable abbrev chartedSpace : ChartedSpace E X :=
  ⟨_, fun x ↦ (p.sheet x).symm, p.mem_sheet_target, mem_range_self⟩
include p in
theorem locallyCompactSpace [LocallyCompactSpace E] : LocallyCompactSpace X :=
  let _ := p.chartedSpace
  ChartedSpace.locallyCompactSpace E X
include p in
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace E] : LocallyPathConnectedSpace X :=
  let _ := p.chartedSpace
  ChartedSpace.locallyPathConnectedSpace E X
variable {T : Type*} [TopologicalSpace T] {β : T → X} {ψ : T → E} {w : T}
theorem eventuallyEq_sheet_comp (hβ : ContinuousAt β w) (lifts : p ∘ β =ᶠ[𝓝 w] ψ) :
    β =ᶠ[𝓝 w] p.sheet (β w) ∘ ψ := by
  filter_upwards [hβ.eventually (p.eventually_sheet_apply (β w)), lifts] with t on_sheet above
  exact on_sheet.symm.trans (congrArg _ above)
theorem nhds_le_map_of_lifts (hβ : ContinuousAt β w) (lifts : p ∘ β =ᶠ[𝓝 w] ψ) (hψ : IsOpenMap ψ) :
    𝓝 (β w) ≤ map β (𝓝 w) :=
  calc 𝓝 (β w) = map (p.sheet (β w)) (𝓝 (ψ w)) := lifts.eq_of_nhds ▸ (p.map_sheet_nhds _).symm
    _ ≤ map (p.sheet (β w)) (map ψ (𝓝 w)) := map_mono (hψ.nhds_le w)
    _ = map β (𝓝 w) := (map_congr (p.eventuallyEq_sheet_comp hβ lifts)).symm
structure IsSectionOn (s : E → X) (B : Set E) : Prop where
  continuousOn : ContinuousOn s B
  apply_eq : ∀ ξ ∈ B, p (s ξ) = ξ
theorem isSectionOn_sheet (x : X) : p.IsSectionOn (p.sheet x) (p.sheet x).source where
  continuousOn := (p.sheet x).continuousOn
  apply_eq _ := p.apply_sheet
namespace IsSectionOn
variable {p} {s t : E → X} {B B' : Set E} {ξ : E}
theorem mono (hs : p.IsSectionOn s B) (h : B' ⊆ B) : p.IsSectionOn s B' where
  continuousOn := hs.continuousOn.mono h
  apply_eq ξ hξ := hs.apply_eq ξ (h hξ)
theorem eventuallyEq_sheet (hs : p.IsSectionOn s B) (hξ : B ∈ 𝓝 ξ) : s =ᶠ[𝓝 ξ] p.sheet (s ξ) :=
  p.eventuallyEq_sheet_comp (hs.continuousOn.continuousAt hξ) (eventually_of_mem hξ hs.apply_eq)
theorem eqOn [T2Space X] (hs : p.IsSectionOn s B) (ht : p.IsSectionOn t B)
    (hB : IsPreconnected B) {ξ : E} (hξ : ξ ∈ B) (h : s ξ = t ξ) : EqOn s t B :=
  (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn p.isLocalHomeomorph.isLocallyInjective hB
    hs.continuousOn ht.continuousOn (fun η hη ↦ (hs.apply_eq η hη).trans (ht.apply_eq η hη).symm)
    hξ h
end IsSectionOn
end Topology
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : RiemannDomain X E)
theorem exists_isSectionOn_of_isCoveringMapOn {Ω B : Set E} (hp : IsCoveringMapOn p Ω)
    (convex : Convex ℝ B) (hBΩ : B ⊆ Ω) {x : X} (hx : p x ∈ B) :
    ∃ s, p.IsSectionOn s B ∧ s (p x) = x :=
  have ⟨s, continuousOn, apply_eq, through⟩ :=
    hp.exists_continuousOn_lift convex continuousOn_id hBΩ hx rfl
  ⟨s, ⟨continuousOn, apply_eq⟩, through⟩
end RiemannDomain
end

-- Lib.Complex.Plurisubharmonic.Basic
section
open Filter Topology Set Metric Real
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] {w w₁ w₂ : E → EReal}
  {φ : E → ℝ} {z : E}
theorem ContDiffAt.add_mul_norm_sq {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z) (c : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ h t + c * ‖t‖ ^ 2) z ∧
      leviFormDiag (fun t ↦ h t + c * ‖t‖ ^ 2) z 1 = leviFormDiag h z 1 + c := by
  have square : ContDiffAt ℝ 2 (fun t : ℂ ↦ c * ‖t‖ ^ 2) z :=
    contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ)
  exact ⟨hh.add square, by simp [leviFormDiag_add hh square, leviFormDiag_const_mul,
    leviFormDiag_norm_sq_id]⟩
theorem SeveralVariables.TouchesFromAbove.comp {φ w z} (hφ : TouchesFromAbove φ w z) {g : E' → E} {x : E'}
    (hg : ContDiffAt ℂ 2 g x) (eq : g x = z) : TouchesFromAbove (φ ∘ g) (w ∘ g) x := by
  subst eq
  exact ⟨hφ.contDiffAt.comp x (hg.restrict_scalars ℝ), hg.continuousAt hφ.eventually_le, hφ.eq⟩
theorem SeveralVariables.TouchesFromAbove.le_leviFormDiag [CompleteSpace E] (hφ : TouchesFromAbove φ w z) {v : E}
    {c : ℝ} (line : LaplacianGE (fun t ↦ w (z + t • v)) c) : c ≤ leviFormDiag φ z v := by
  rw [← leviFormDiag_comp_line hφ.contDiffAt]
  exact line _ (hφ.comp (by fun_prop) (by simp))
theorem SeveralVariables.TouchesFromAbove.inv_mul {φ} {w : E → EReal} {z} {a : ℝ}
    (hφ : TouchesFromAbove φ (a * w ·) z) (ha : 0 < a) : TouchesFromAbove (a⁻¹ * φ ·) w z :=
  have cancel (x : EReal) : x = (a⁻¹ : ℝ) * (a * x) := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
  ⟨contDiffAt_const.mul hφ.1, hφ.2.mono fun t le ↦ by grw [cancel (w t), le, EReal.coe_mul],
    by rw [cancel (w z), hφ.eq, EReal.coe_mul]⟩
theorem SeveralVariables.exists_le_sub_mul_norm_sq_of_not_laplacianGE {u : ℂ → EReal} (not : ¬LaplacianGE u 0) :
    ∃ ψ : ℂ → ℝ, u 0 = ψ 0 ∧ ∃ c > 0, ∀ᶠ t in 𝓝 0,
      ContDiffAt ℝ 2 ψ t ∧ leviFormDiag ψ t 1 < 0 ∧ u t ≤ (ψ t - c * ‖t‖ ^ 2 : ℝ) := by
  obtain ⟨φ, ⟨smooth, le, eq⟩, neg⟩ := by simpa [LaplacianGE] using not
  obtain ⟨c, hc, lt : c < -leviFormDiag φ 0 1⟩ := exists_between (neg_pos.2 neg)
  let ψ (t) := φ t + c * ‖t‖ ^ 2
  obtain ⟨hψ : ContDiffAt ℝ 2 ψ 0, levi⟩ := smooth.add_mul_norm_sq c
  have near : ∀ᶠ t in 𝓝 0, leviFormDiag ψ t 1 < 0 :=
    (continuousAt_leviFormDiag (y := id) hψ continuousAt_id continuousAt_const).eventually_lt_const
      (levi.trans_lt (by linarith))
  exact ⟨ψ, by simpa [ψ], c, hc, (hψ.eventually (by simp)).and (near.and (by simpa [ψ]))⟩
theorem SeveralVariables.laplacianGE_const (a : EReal) : LaplacianGE (fun _ ↦ a) 0 := by
  rintro φ ⟨smooth, le, rfl⟩
  exact leviFormDiag_nonneg_of_isLocalMin smooth (mod_cast le) 1
namespace SeveralVariables.LaplacianGE
variable {u v : ℂ → EReal} {c c' : ℝ}
theorem of_eq_bot (bot : u 0 = ⊥) : LaplacianGE u c :=
  fun _ touches ↦ by simpa [bot] using touches.eq
theorem mono (hu : LaplacianGE u c) (le : c' ≤ c) : LaplacianGE u c' :=
  fun φ touches ↦ le.trans (hu φ touches)
theorem of_eventuallyLE (hu : LaplacianGE u c) (le : u ≤ᶠ[𝓝 0] v) (eq : u 0 = v 0) :
    LaplacianGE v c :=
  fun φ ⟨smooth, above, meets⟩ ↦ hu φ ⟨smooth, le.trans above, eq.trans meets⟩
theorem add (hu : LaplacianGE u c) {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    LaplacianGE (fun t ↦ u t + g t) (c + leviFormDiag g 0 1) := by
  intro φ ⟨smooth, above, eq⟩
  have touches : TouchesFromAbove (fun t ↦ φ t - g t) u 0 :=
    ⟨smooth.sub hg, by simpa [EReal.le_sub_iff_add_le], by simp [← eq, EReal.add_sub_cancel_right]⟩
  linarith [hu _ touches, leviFormDiag_sub smooth hg 1]
theorem add_log_of_minorant (hu : LaplacianGE u c) {f q : ℂ → ℝ} {m : ℂ → ℂ}
    (hm : AnalyticAt ℂ m 0) (hq : ContinuousAt q 0) (touches : ‖m 0‖ = f 0)
    (below : ∀ᶠ t in 𝓝 0, ‖m t‖ ≤ exp (-(‖t‖ ^ 2 * q t)) * f t) :
    LaplacianGE (fun t ↦ u t + ENNReal.log ‖f t‖ₑ) (c + q 0) := by
  obtain zero | ne := eq_or_ne (m 0) 0
  · exact .of_eq_bot (by simp [← touches, zero])
  suffices ∀ b < q 0, LaplacianGE (fun t ↦ u t + ENNReal.log ‖f t‖ₑ) (c + b) from fun φ test ↦
    le_sub_iff_add_le'.1 <| le_of_forall_lt_imp_le_of_dense fun b lt ↦
      le_sub_iff_add_le'.2 (this b lt φ test)
  intro b lt
  obtain ⟨smooth, levi⟩ := (hm.contDiffAt_log_norm ne).add_mul_norm_sq b
  have minorant : LaplacianGE (fun t ↦ u t + (log ‖m t‖ + b * ‖t‖ ^ 2 : ℝ)) (c + b) :=
    (hu.add smooth).mono (by simp [levi, leviFormDiag_log_norm hm ne])
  refine minorant.of_eventuallyLE ?_ (by simp [← touches, ENNReal.log_enorm_of_ne_zero ne])
  filter_upwards [hm.continuousAt.eventually_ne ne, hq.eventually_const_lt lt, below]
    with t ne b_lt below
  rw [Real.exp_neg, le_inv_mul_iff₀' (exp_pos _)] at below
  gcongr
  calc _ = ENNReal.log ‖‖m t‖ * exp (‖t‖ ^ 2 * b)‖ₑ := by
        simp [ENNReal.log_enorm_of_ne_zero, log_mul, ne, mul_comm, -eNorm_mul]
    _ ≤ ENNReal.log ‖f t‖ₑ := by grw [eNorm_eq_ofReal (by positivity), b_lt, below, ofReal_le_eNorm]
theorem const_mul (hu : LaplacianGE u c) {a : ℝ} (ha : 0 ≤ a) :
    LaplacianGE (fun t ↦ a * u t) (a * c) := by
  obtain rfl | pos := ha.eq_or_lt
  · simpa using laplacianGE_const 0
  intro φ hφ
  simpa only [leviFormDiag_const_mul, le_inv_mul_iff₀ pos] using hu _ (hφ.inv_mul pos)
end SeveralVariables.LaplacianGE
theorem SeveralVariables.PlurisubharmonicAt.comp {g : E' → E} {x : E'} (h : PlurisubharmonicAt w (g x))
    (hg : AnalyticAt ℂ g x) : PlurisubharmonicAt (w ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, h.2,
    fun γ hγ centre ↦ h.laplacianGE (g ∘ γ) (hg.comp_of_eq hγ centre) (congrArg g centre)⟩
theorem SeveralVariables.PlurisubharmonicAt.leviFormDiag_nonneg [CompleteSpace E] (h : PlurisubharmonicAt w z)
    (touches : TouchesFromAbove φ w z) (v : E) : 0 ≤ leviFormDiag φ z v :=
  touches.le_leviFormDiag (h.laplacianGE (z + · • v) (by fun_prop) (by simp))
theorem SeveralVariables.PlurisubharmonicAt.of_eventuallyLE (h : PlurisubharmonicAt w₁ z)
    (hw₂ : UpperSemicontinuousAt w₂ z) (hle : ∀ᶠ y in 𝓝 z, w₁ y ≤ w₂ y) (heq : w₁ z = w₂ z) :
    PlurisubharmonicAt w₂ z where
  upperSemicontinuousAt := hw₂
  ne_top := heq ▸ h.ne_top
  laplacianGE | γ, hγ, rfl => (h.laplacianGE γ hγ rfl).of_eventuallyLE (hγ.continuousAt hle) heq
theorem SeveralVariables.PlurisubharmonicAt.congr (h : PlurisubharmonicAt w₁ z) (heq : w₁ =ᶠ[𝓝 z] w₂) :
    PlurisubharmonicAt w₂ z := by
  refine h.of_eventuallyLE (fun c hc ↦ ?_) heq.le heq.eq_of_nhds
  filter_upwards [h.upperSemicontinuousAt c (heq.eq_of_nhds.trans_lt hc), heq] with y hlt hy
  exact hy.symm.trans_lt hlt
theorem SeveralVariables.plurisubharmonicAt_const {c : EReal} (hc : c ≠ ⊤) : PlurisubharmonicAt (fun _ ↦ c) z :=
  ⟨upperSemicontinuousAt_const, hc, fun _ _ _ ↦ laplacianGE_const c⟩
theorem SeveralVariables.PlurisubharmonicAt.add_coe [CompleteSpace E] (h : PlurisubharmonicAt w z)
    (hφ : ContDiffAt ℝ 2 φ z) (nonneg : ∀ v, 0 ≤ leviFormDiag φ z v) :
    PlurisubharmonicAt (fun y ↦ w y + φ y) z := by
  refine ⟨h.upperSemicontinuousAt.add_coe hφ.continuousAt,
    EReal.add_ne_top h.ne_top (EReal.coe_ne_top _), ?_⟩
  rintro γ hγ rfl
  have on_disc : 0 ≤ leviFormDiag (φ ∘ γ) 0 1 := leviFormDiag_comp_right hφ hγ 1 ▸ nonneg _
  exact ((h.laplacianGE γ hγ rfl).add (hφ.comp 0 (hγ.contDiffAt.restrict_scalars ℝ))).mono
    (by simpa)
theorem SeveralVariables.plurisubharmonicAt_coe [CompleteSpace E] (hφ : ContDiffAt ℝ 2 φ z)
    (nonneg : ∀ v, 0 ≤ leviFormDiag φ z v) : PlurisubharmonicAt (φ ·) z := by
  simpa using (plurisubharmonicAt_const EReal.zero_ne_top).add_coe hφ nonneg
theorem SeveralVariables.plurisubharmonicAt_mul_norm_sq_sub {u : ℂ → ℝ} {z : ℂ} {b : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (le : leviFormDiag u z 1 ≤ b) : PlurisubharmonicAt (fun t ↦ (b * ‖t‖ ^ 2 - u t : ℝ)) z := by
  obtain ⟨square, levi⟩ := by simpa using (contDiffAt_const (x := z) (c := 0)).add_mul_norm_sq b
  refine plurisubharmonicAt_coe (square.sub hu) fun v ↦ ?_
  rw [← mul_one v, ← smul_eq_mul, leviFormDiag_smul_right, leviFormDiag_sub square hu, levi]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 le)
theorem SeveralVariables.PlurisubharmonicAt.const_mul (h : PlurisubharmonicAt w z) {c : ℝ} (hc : 0 ≤ c) :
    PlurisubharmonicAt (fun y ↦ c * w y) z := by
  have multiple : ContinuousAt (fun x : EReal ↦ c * x) (w z) :=
    EReal.Tendsto.const_mul tendsto_id (by simp) (by simp)
  exact ⟨multiple.comp_upperSemicontinuousAt h.1 (monotone_mul_left_of_nonneg (mod_cast hc)),
    by simp [EReal.mul_ne_top, hc, h.ne_top],
    fun γ hγ centre ↦ mul_zero c ▸ (h.laplacianGE γ hγ centre).const_mul hc⟩
theorem SeveralVariables.PlurisubharmonicAt.max (h₁ : PlurisubharmonicAt w₁ z) (h₂ : PlurisubharmonicAt w₂ z) :
    PlurisubharmonicAt (fun y ↦ max (w₁ y) (w₂ y)) z := by
  obtain hw₁ | hw₂ := max_choice (w₁ z) (w₂ z)
  · exact h₁.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_left ..) hw₁.symm
  · exact h₂.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_right ..) hw₂.symm
theorem SeveralVariables.PlurisubharmonicAt.add_mul_log_norm [CompleteSpace E] (h : PlurisubharmonicAt w z) (a : ℝ)
    {f : E → ℂ} (hf : AnalyticAt ℂ f z) (ne : f z ≠ 0) :
    PlurisubharmonicAt (fun x ↦ w x + (a * log ‖f x‖ : ℝ)) z :=
  h.add_coe (contDiffAt_const.mul (hf.contDiffAt_log_norm ne))
    (by simp [leviFormDiag_const_mul, leviFormDiag_log_norm hf ne])
theorem SeveralVariables.PlurisubharmonicAt.add_log_enorm (h : PlurisubharmonicAt w z) {f : E → F}
    (hf : AnalyticAt ℂ f z) : PlurisubharmonicAt (fun y ↦ w y + ENNReal.log ‖f y‖ₑ) z := by
  have usc := h.upperSemicontinuousAt.add'
    (ENNReal.continuous_log.continuousAt.comp hf.continuousAt.eNorm).upperSemicontinuousAt
    (EReal.continuousAt_add (.inl h.ne_top) (.inr (by simp)))
  refine ⟨usc, EReal.add_ne_top h.ne_top (by simp), ?_⟩
  rintro γ hγ rfl
  obtain ⟨l, norm_l, hl⟩ := exists_dual_vector'' ℂ (f (γ 0))
  have below (t) : ‖l (f (γ t))‖ ≤ ‖f (γ t)‖ := by simpa using l.le_of_opNorm_le norm_l _
  simpa using! (h.laplacianGE γ hγ rfl).add_log_of_minorant (f := fun t ↦ ‖f (γ t)‖) (q := 0)
    ((l.analyticAt _).comp (hf.comp hγ)) continuousAt_const (by simp [hl]) (by simp [below])
theorem SeveralVariables.plurisubharmonicAt_log_enorm {f : E → F} (hf : AnalyticAt ℂ f z) :
    PlurisubharmonicAt (fun y ↦ ENNReal.log ‖f y‖ₑ) z := by
  simpa using (plurisubharmonicAt_const EReal.zero_ne_top).add_log_enorm hf
end
end

-- Lib.Complex.ArcMonodromy
section
open Complex Filter Topology
open scoped Real
theorem Complex.eventually_nhds_of_comap_re {P : ℂ → Prop}
    (hP : ∀ᶠ ζ in comap re atBot, P ζ) : ∀ᶠ ζ in comap re atBot, ∀ᶠ η in 𝓝 ζ, P η := by
  obtain ⟨a, -, far⟩ := (atBot_basis_Iio.comap re).eventually_iff.1 hP
  exact (tendsto_comap.eventually_lt_atBot a).mono fun ζ hζ ↦
    ((continuous_re.tendsto ζ).eventually_lt_const hζ).mono far
namespace Complex
instance : (comap re atBot).NeBot := atBot_neBot.comap_of_surj re_surjective
theorem tendsto_div_comap_re_atBot (N : ℕ+) :
    Tendsto (· / (N : ℕ) : ℂ → ℂ) (comap re atBot) (comap re atBot) := by
  simpa [Function.comp_def] using tendsto_comap.atBot_div_const (Nat.cast_pos.2 N.pos)
theorem map_pow_nhdsNE_zero (N : ℕ) [NeZero N] : map (· ^ N) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] 0 := by
  have preimage : (· ^ N) ⁻¹' {0}ᶜ = ({0}ᶜ : Set ℂ) := by simp [Set.ext_iff, NeZero.ne N]
  nth_rw 1 [← preimage]
  rw [nhdsWithin, map_inf_principal_preimage, (isOpenQuotientMap_pow N).map_nhds_eq,
    zero_pow (NeZero.ne N), nhdsWithin]
end Complex
theorem Complex.exists_periodic_eventuallyEq_exp {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] 0, P s) :
    ∃ e : ℂ → ℂ, Continuous e ∧ e.Periodic (2 * π * I) ∧ (∀ ζ, P (e ζ)) ∧
      e =ᶠ[comap re atBot] exp := by
  obtain ⟨a, -, far⟩ := (atBot_basis.comap re).eventually_iff.1 (map_exp_comap_re_atBot.le hP)
  refine ⟨fun ζ ↦ exp (ζ - (max (ζ.re - a) 0 : ℝ)), by fun_prop, fun ζ ↦ ?_, fun ζ ↦ far ?_,
    (tendsto_comap.eventually_le_atBot a).mono fun ζ hζ ↦ by simp [hζ]⟩
  · simpa [add_sub_right_comm] using exp_periodic _
  · simp [← sub_le_iff_le_add']
structure IsArcLift {G Z E : Type*} [SMul G Z] [TopologicalSpace Z] (q : Z → E) (σ : ℂ → E) (g : G)
    (τ : ℂ → Z) : Prop where
  continuous : Continuous τ
  turn (ζ : ℂ) : τ (ζ + 2 * π * I) = g • τ ζ
  lifts : q ∘ τ =ᶠ[comap re atBot] σ ∘ exp
variable {G Z X V : Type*} [Group G] [MulAction G Z] [TopologicalSpace Z] {q : Z → X}
  {σ : ℂ → X} {g : G} {τ : ℂ → Z}
theorem IsQuotientCoveringMap.exists_isArcLift [TopologicalSpace X]
    (hq : IsQuotientCoveringMap q G)
    (hσ : ∀ᶠ s in 𝓝[≠] 0, ContinuousAt σ s) : ∃ (g : G) (τ : _), IsArcLift q σ g τ := by
  obtain ⟨e, he, periodic, continuousAt, eq⟩ := exists_periodic_eventuallyEq_exp hσ
  obtain ⟨z, hz⟩ := hq.surjective (σ (e 0))
  obtain ⟨τ, ⟨-, lifts : q ∘ τ = σ ∘ e⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨σ ∘ e, continuous_iff_continuousAt.2 fun ζ ↦ (continuousAt ζ).comp he.continuousAt⟩ 0 z hz
  obtain ⟨g, turn⟩ := hq.exists_eq_smul_of_comp_eq τ.continuous (τ' := τ ∘ (· + 2 * π * I))
    (by fun_prop) (by rw [← Function.comp_assoc, lifts]; exact (periodic.comp σ).funext)
  exact ⟨g, τ, τ.continuous, turn, lifts ▸ eq.fun_comp σ⟩
namespace IsArcLift
variable (lift : IsArcLift q σ g τ)
include lift
theorem pow (N : ℕ+) : IsArcLift q (σ <| · ^ (N : ℕ)) (g ^ (N : ℕ)) (τ <| N * ·) where
  continuous := lift.continuous.comp (by fun_prop)
  turn ζ := by simpa [mul_add] using Function.Semiconj.iterate_right lift.turn N (N * ζ)
  lifts := by
    have far : Tendsto (fun ζ : ℂ ↦ N * ζ) (comap re atBot) (comap re atBot) := by
      simpa [Function.comp_def] using tendsto_comap.const_mul_atBot (Nat.cast_pos.2 N.pos)
    simpa [Function.comp_def, exp_nat_mul] using lift.lifts.comp_tendsto far
theorem map {G' Z' : Type*} [SMul G' Z'] [TopologicalSpace Z'] {q' : Z' → V}
    {F : Z → Z'} {f : X → V}
    {g' : G'} (hF : Continuous F) (above : q' ∘ F = f ∘ q) (moves : ∀ z, F (g • z) = g' • F z) :
    IsArcLift q' (f ∘ σ) g' (F ∘ τ) :=
  ⟨hF.comp lift.continuous, by simp [lift.turn, moves],
    .trans (.of_eq congr($above ∘ τ)) (lift.lifts.fun_comp f)⟩
theorem comp_log_exp {f : Z → V} (fixed : ∀ z, f (g • z) = f z) : (f ∘ τ ∘ log) ∘ exp = f ∘ τ := by
  ext ζ
  have periodic : Function.Periodic (f ∘ τ) (2 * π * I) := fun ζ ↦ by simp [lift.turn, fixed]
  obtain ⟨n, log_eq⟩ := log_exp_exists ζ
  simpa [log_eq] using periodic.int_mul n ζ
theorem eventuallyEq_log : q ∘ τ ∘ log =ᶠ[𝓝[≠] 0] σ := by
  filter_upwards [eventually_comap.1 (comap_exp_nhdsNE.le lift.lifts), self_mem_nhdsWithin]
    with s eq ne
  simpa [exp_log ne] using eq _ (exp_log ne)
end IsArcLift
end

-- Lib.AsymptoticSpectrum.Tensor.RealPowers
section
open Real AddMonoidAlgebra
open scoped NNReal
noncomputable section
namespace Tensor
variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O]
variable (O) in
structure ValuedPoint where
  val : Valuation O ℝ≥0
  le_one (a) : val a ≤ 1
namespace ValuedPoint
def Ω (_ : ValuedPoint O) : Type := O[ℝ]
deriving CommRing
variable (v : ValuedPoint O)
instance : ValuedSeminormedRing v.Ω :=
  { (inferInstance : CommRing v.Ω), (0 : AddGroupSeminorm v.Ω).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero 0).ge
    abv := v.val.monoidGauss
      ⟨fun w => ⟨exp w, exp_nonneg w⟩, NNReal.eq exp_zero, fun _ _ => NNReal.eq (exp_add ..)⟩
    norm_one_le := zero_le_one }
instance : Algebra R v.Ω := inferInstanceAs (Algebra R O[ℝ])
instance : IsScalarTower R O v.Ω := inferInstanceAs (IsScalarTower R O O[ℝ])
theorem norm_eq_zero (a : v.Ω) : ‖a‖ = 0 := rfl
def realPower : AddChar ℝ v.Ω := AddChar.toMonoidHomEquiv.symm (of O ℝ)
@[simp] theorem abv_realPower (w) : abv v.Ω (v.realPower w) = exp w :=
  (congrArg NNReal.toReal (v.val.supTerms_single _ w 1)).trans <| by
    rw [map_one, one_mul]
    rfl
@[simp] theorem abv_algebraMap (a : R) : abv v.Ω (algebraMap R v.Ω a) = v.val (algebraMap R O a) :=
  (v.val.supTerms_single _ 0 _).trans (by simp)
end ValuedPoint
end Tensor
end
end

-- New.ModP.SpectralMeasure.ResidueReduction
section
open Function Discrete
theorem ZMod.cast_cast_of_dvd {q m l : ℕ} (h : l ∣ m) (x : ZMod q) :
    ((x.cast : ZMod m).cast : ZMod l) = x.cast := by
  rw [← intCast_cast x, cast_intCast h, intCast_cast]
namespace ModP
variable {p j n : ℕ}
abbrev reductionHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) :=
  (ZMod.castHom (pow_dvd_pow p h) _).toAddMonoidHom
theorem isBalanced_reduction (h : j ≤ n) : IsBalanced (reductionHom (p := p) h) :=
  .of_surjective_addMonoidHom _ (ZMod.castHom_surjective (pow_dvd_pow p h))
theorem exact_nsmul_reductionHom (h : j ≤ n) :
    Exact (nsmulAddMonoidHom (p ^ j)) (reductionHom (p := p) h) := fun d => by
  constructor
  ·
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d
    intro zero
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ j)).1 (by simpa using zero)
    exact ⟨m, by simp⟩
  · rintro ⟨e, rfl⟩
    exact (map_nsmul ..).trans (ZModModule.char_nsmul_eq_zero ..)
end ModP
end

-- Lib.LFunction.Dedekind.VonMangoldt
section
open ArithmeticFunction Asymptotics IsDedekindDomain Module Complex
namespace NumberField
variable (F : Type*) [Field F] [NumberField F]
theorem finite_setOf_absNorm_pow_eq (n : ℕ) :
    {x : HeightOneSpectrum (𝓞 F) × ℕ+ | Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n}.Finite := by
  refine ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n).prod
    ((Set.finite_Iic n).preimage PNat.coe_injective.injOn)).subset ?_
  rintro ⟨v, j⟩ rfl
  exact ⟨Nat.le_self_pow j.ne_zero _, (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v)).le⟩
noncomputable def primePowersOfNorm (n : ℕ) : Finset (HeightOneSpectrum (𝓞 F) × ℕ+) :=
  (finite_setOf_absNorm_pow_eq F n).toFinset
variable {F}
@[simp] theorem mem_primePowersOfNorm {n : ℕ} {x : HeightOneSpectrum (𝓞 F) × ℕ+} :
    x ∈ primePowersOfNorm F n ↔ Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n :=
  Set.Finite.mem_toFinset _
theorem injOn_fst_primePowersOfNorm (n : ℕ) :
    Set.InjOn Prod.fst (primePowersOfNorm F n : Set (HeightOneSpectrum (𝓞 F) × ℕ+)) := by
  rintro ⟨v, j⟩ hj ⟨w, k⟩ hk (rfl : v = w)
  exact Prod.ext rfl <| PNat.eq <| Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) <|
    (mem_primePowersOfNorm.1 hj).trans (mem_primePowersOfNorm.1 hk).symm
theorem exists_p_pow_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f > 0, v.p ^ f = Ideal.absNorm v.asIdeal :=
  ⟨_, v.asIdeal.inertiaDeg_pos ℤ, Ideal.pow_inertiaDeg ..⟩
theorem finsum_logNorm_le {n : ℕ} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, ∃ i > 0, v.p ^ i = n) : ∑ᶠ v ∈ S, v.logNorm ≤ finrank ℚ F * Λ n := by
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [mul_nonneg]
  obtain ⟨i, hi, rfl⟩ := hS v hv
  have dvd (w) (hw : w ∈ S) : w.p ∣ v.p :=
    have ⟨k, hk, eq⟩ := hS w hw
    w.prime_p.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ hk.ne')
  rw [← finrank_mul_truncatedCount, vonMangoldt_apply_pow hi.ne',
    vonMangoldt_apply_prime v.prime_p]
  grw [truncatedCount_le_log_of_p_dvd v.prime_p.ne_zero dvd]
variable (F)
noncomputable def vonMangoldt (n : ℕ) : ℝ := ∑ x ∈ primePowersOfNorm F n, x.1.logNorm
theorem vonMangoldt_nonneg (n : ℕ) : 0 ≤ vonMangoldt F n :=
  Finset.sum_nonneg fun x _ => x.1.logNorm_pos.le
theorem vonMangoldt_le (n : ℕ) : vonMangoldt F n ≤ finrank ℚ F * Λ n := by
  rw [vonMangoldt, ← finsum_mem_coe_finset, ← finsum_mem_image (injOn_fst_primePowersOfNorm n)]
  refine finsum_logNorm_le (Set.forall_mem_image.2 fun ⟨v, j⟩ hx => ?_)
  obtain ⟨f, pos, norm_eq⟩ := exists_p_pow_eq v
  exact ⟨f * j, mul_pos pos j.pos, by rw [pow_mul, norm_eq, mem_primePowersOfNorm.1 hx]⟩
theorem isBigO_vonMangoldt : (fun n => (vonMangoldt F n : ℂ)) =O[⊤] ⇑Λ :=
  LSeries.isBigO_vonMangoldt_of_le (vonMangoldt_nonneg F) (vonMangoldt_le F)
variable {F} {t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ}
variable (t) in
noncomputable def weightedVonMangoldt (n : ℕ) : ℂ :=
  ∑ x ∈ primePowersOfNorm F n, t x.1 x.2 * x.1.logNorm
theorem weightedVonMangoldt_one :
    weightedVonMangoldt (F := F) (fun _ _ => 1) = fun n => ↑(vonMangoldt F n) := by
  ext
  simp [weightedVonMangoldt, vonMangoldt]
theorem isBigO_weightedVonMangoldt {C : ℝ} (ht : ∀ v j, ‖t v j‖ ≤ C) :
    weightedVonMangoldt t =O[⊤] ⇑Λ := by
  refine .trans (.of_bound C (.of_forall fun n => ?_)) (isBigO_vonMangoldt F)
  rw [Complex.norm_of_nonneg (vonMangoldt_nonneg F n), vonMangoldt, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x _ => ?_
  have := x.1.logNorm_pos.le
  grw [norm_mul, Complex.norm_of_nonneg this, ht]
end NumberField
end
