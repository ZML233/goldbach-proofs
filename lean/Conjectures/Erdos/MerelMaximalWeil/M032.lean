import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M017
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023

section Src_DotTwoChevalleyPort032

noncomputable section

open Polynomial IsDedekindDomain IntermediateField

universe u

def ValuationSubring.toSubalgebraOfBase {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]
    (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) : Subalgebra K L :=
  { O.toSubring with algebraMap_mem' := hK }

theorem ValuationSubring.mem_toSubalgebraOfBase_iff {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]
    (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) {x : L} : x ∈ O.toSubalgebraOfBase hK ↔ x ∈ O :=
  Iff.rfl

theorem ValuationSubring.integers_toSubalgebraOfBase {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]
    (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) : O.valuation.Integers (O.toSubalgebraOfBase hK) where
  hom_inj := Subtype.val_injective
  map_le_one a := (O.valuation_le_one_iff _).mpr a.2
  exists_of_le_one r hr := ⟨⟨r, O.mem_of_valuation_le_one r hr⟩, rfl⟩

namespace AlgebraicCurve

namespace CurveModel

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

def aevalAdjoin (s : L) : K[X] →ₐ[K] Algebra.adjoin K ({s} : Set L) :=
  (aeval (R := K) s).codRestrict (Algebra.adjoin K ({s} : Set L))
    (fun p => by simp [Algebra.adjoin_singleton_eq_range_aeval])

theorem aevalAdjoin_surjective (s : L) : Function.Surjective (aevalAdjoin K s) := by
  rintro ⟨x, hx⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p, rfl⟩

scoped instance isPrincipalIdealRing_adjoin_singleton (s : L) :
    IsPrincipalIdealRing (Algebra.adjoin K ({s} : Set L)) :=
  IsPrincipalIdealRing.of_surjective (aevalAdjoin K s).toRingHom (aevalAdjoin_surjective K s)

scoped instance isDedekindDomain_adjoin_singleton (s : L) :
    IsDedekindDomain (Algebra.adjoin K ({s} : Set L)) :=
  inferInstance

def chartRing (S : Set L) : Subalgebra K L where
  carrier := {x | IsIntegral (Algebra.adjoin K S) x}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isIntegral_one; add_mem' ha hb := ha.add hb
  zero_mem' := isIntegral_zero
  algebraMap_mem' a := by
    have : IsIntegral (Algebra.adjoin K S)
        (algebraMap (Algebra.adjoin K S) L (algebraMap K (Algebra.adjoin K S) a)) :=
      isIntegral_algebraMap
    simpa [← IsScalarTower.algebraMap_apply] using this

theorem mem_chartRing_iff {S : Set L} {x : L} :
    x ∈ chartRing K S ↔ IsIntegral (Algebra.adjoin K S) x := Iff.rfl

theorem adjoin_le_chartRing (S : Set L) : Algebra.adjoin K S ≤ chartRing K S := by
  intro x hx
  rw [mem_chartRing_iff]
  have : IsIntegral (Algebra.adjoin K S) (algebraMap (Algebra.adjoin K S) L ⟨x, hx⟩) :=
    isIntegral_algebraMap
  exact this

theorem subset_chartRing (S : Set L) : S ⊆ (chartRing K S : Set L) := fun _ hx =>
  adjoin_le_chartRing K S (Algebra.subset_adjoin hx)

theorem chartRing_mono {S S' : Set L} (h : S ⊆ S') : chartRing K S ≤ chartRing K S' := by
  intro x hx
  rw [mem_chartRing_iff] at hx ⊢
  have := hx.map_of_comp_eq (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
    (RingHom.id L) (by ext a; rfl)
  simpa using this

abbrev chartIncl {S S' : Set L} (h : S ⊆ S') : chartRing K S →ₐ[K] chartRing K S' :=
  Subalgebra.inclusion (chartRing_mono K h)

theorem coe_chartIncl {S S' : Set L} (h : S ⊆ S') (x : chartRing K S) :
    (chartIncl K h x : L) = x :=
  Subalgebra.coe_inclusion _ x

theorem chartIncl_injective {S S' : Set L} (h : S ⊆ S') :
    Function.Injective (chartIncl K h) :=
  Subalgebra.inclusion_injective _

instance algebraAdjoin (S : Set L) : Algebra (Algebra.adjoin K S) (chartRing K S) :=
  (Subalgebra.inclusion (adjoin_le_chartRing K S)).toRingHom.toAlgebra

instance isScalarTower_adjoin (S : Set L) :
    IsScalarTower (Algebra.adjoin K S) (chartRing K S) L :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance isScalarTower_base_adjoin (S : Set L) :
    IsScalarTower K (Algebra.adjoin K S) (chartRing K S) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance isIntegralClosure (S : Set L) : IsIntegralClosure (chartRing K S) (Algebra.adjoin K S) L
  where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

section OneGenerator

variable (s : L) [FiniteDimensional K⟮s⟯ L] [CharZero K]

scoped instance charZero_adjoin_simple : CharZero K⟮s⟯ :=
  charZero_of_injective_algebraMap (algebraMap K K⟮s⟯).injective

scoped instance isSeparable_adjoin_simple : Algebra.IsSeparable K⟮s⟯ L :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

open scoped IntermediateField.algebraAdjoinAdjoin in
instance isDedekindDomain_chartRing : IsDedekindDomain (chartRing K ({s} : Set L)) :=
  IsIntegralClosure.isDedekindDomain (Algebra.adjoin K ({s} : Set L)) K⟮s⟯ L _

open scoped IntermediateField.algebraAdjoinAdjoin in
instance finite_chartRing :
    Module.Finite (Algebra.adjoin K ({s} : Set L)) (chartRing K ({s} : Set L)) :=
  IsIntegralClosure.finite (Algebra.adjoin K ({s} : Set L)) K⟮s⟯ L _

open scoped IntermediateField.algebraAdjoinAdjoin in
instance isFractionRing_chartRing : IsFractionRing (chartRing K ({s} : Set L)) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin K ({s} : Set L)) K⟮s⟯ L _

instance finiteType_chartRing : Algebra.FiniteType K (chartRing K ({s} : Set L)) :=
  (Algebra.FiniteType.adjoin_of_finite (R := K) (Set.finite_singleton s)).trans
    (inferInstance : Algebra.FiniteType (Algebra.adjoin K ({s} : Set L)) (chartRing K ({s} : Set
      L)))

instance isNoetherianRing_chartRing : IsNoetherianRing (chartRing K ({s} : Set L)) :=
  inferInstance

end OneGenerator

section Valuation

variable {K}

theorem adjoin_le_valuationSubring (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) {S : Set L} (hS : S ⊆ O) {y : L}
    (hy : y ∈ Algebra.adjoin K S) : y ∈ O := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hS hy
  | algebraMap a => exact hK a
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

theorem chartRing_le_valuationSubring (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) {S : Set L} (hS : S ⊆ O) {x : L}
    (hx : x ∈ chartRing K S) : x ∈ O := by
  have hle : Algebra.adjoin K S ≤ O.toSubalgebraOfBase hK :=
    fun y hy => adjoin_le_valuationSubring O hK hS hy
  have hxO : IsIntegral (O.toSubalgebraOfBase hK) x := by
    have := ((mem_chartRing_iff K).mp hx).map_of_comp_eq (Subalgebra.inclusion hle).toRingHom
      (RingHom.id L) (by ext a; rfl)
    simpa using this
  exact O.mem_of_valuation_le_one x
    ((O.integers_toSubalgebraOfBase hK).isIntegral_iff_v_le_one.mp hxO)

variable (K)
variable (s : L)

def centre (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) :
    Ideal (chartRing K ({s} : Set L)) where
  carrier := {a | O.valuation a < 1}; add_mem' {a b} ha hb := lt_of_le_of_lt (O.valuation.map_add a b) (max_lt ha hb)
  zero_mem' := by
    change O.valuation (0 : L) < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' c a ha := by
    have hc : O.valuation c ≤ 1 := (O.valuation_le_one_iff _).mpr
      (chartRing_le_valuationSubring O hK (Set.singleton_subset_iff.mpr hs) c.2)
    change O.valuation ((c : L) * a) < 1
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt hc ha

theorem mem_centre_iff (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) (a : chartRing K ({s} : Set L)) :
    a ∈ centre K s O hK hs ↔ O.valuation a < 1 := Iff.rfl

theorem valuation_coe_le_one (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) (a : chartRing K ({s} : Set L)) : O.valuation a ≤ 1 :=
  (O.valuation_le_one_iff _).mpr
    (chartRing_le_valuationSubring O hK (Set.singleton_subset_iff.mpr hs) a.2)

theorem valuation_eq_one_of_not_mem_centre (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) {a : chartRing K ({s} : Set L)}
    (ha : a ∉ centre K s O hK hs) : O.valuation a = 1 :=
  le_antisymm (valuation_coe_le_one K s O hK hs a) (not_lt.mp ha)

instance centre_isPrime (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) : (centre K s O hK hs).IsPrime where
  ne_top' := by
    rw [Ne, Ideal.eq_top_iff_one, mem_centre_iff, Subalgebra.coe_one, map_one]
    exact lt_irrefl 1
  mem_or_mem' {a b} hab := by
    by_contra h
    push Not at h
    rw [mem_centre_iff, Subalgebra.coe_mul, map_mul,
      valuation_eq_one_of_not_mem_centre K s O hK hs h.1,
      valuation_eq_one_of_not_mem_centre K s O hK hs h.2, mul_one] at hab
    exact lt_irrefl _ hab

def chartPlaces (s : L) : Set (Place K L) := {v | s ∈ v.toValuationSubring}

theorem mem_chartPlaces_iff {s : L} {v : Place K L} :
    v ∈ chartPlaces K s ↔ s ∈ v.toValuationSubring := Iff.rfl

theorem mem_chartPlaces_or_mem_chartPlaces_inv (v : Place K L) (t : L) :
    v ∈ chartPlaces K t ∨ v ∈ chartPlaces K t⁻¹ :=
  v.toValuationSubring.mem_or_inv_mem t

variable [FiniteDimensional K⟮s⟯ L] [CharZero K]

omit [CharZero K] in
theorem centre_ne_bot (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) (hO : O ≠ ⊤) : centre K s O hK hs ≠ ⊥ := by
  intro hbot
  apply hO
  refine top_unique fun x _ => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := chartRing K ({s} : Set L)) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbc : b ∉ centre K s O hK hs := by rw [hbot]; simpa using hb0
  apply O.mem_of_valuation_le_one
  rw [map_div₀, show O.valuation (algebraMap _ L b) = 1 from
    valuation_eq_one_of_not_mem_centre K s O hK hs hbc, div_one]
  exact valuation_coe_le_one K s O hK hs a

def primeOfValuationSubring (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) (hO : O ≠ ⊤) : HeightOneSpectrum (chartRing K ({s} : Set L)) :=
  ⟨centre K s O hK hs, inferInstance, centre_ne_bot K s O hK hs hO⟩

theorem valuationSubringAtPrime_le (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) (hO : O ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime L (primeOfValuationSubring K s O hK hs hO) ≤ O := by
  intro x hx
  have hx' : ∃ (a b : chartRing K ({s} : Set L)) (_ : b ∈ (centre K s O hK hs).primeCompl),
      x = algebraMap _ L a * (algebraMap _ L b)⁻¹ := hx
  obtain ⟨a, b, hb, rfl⟩ := hx'
  apply O.mem_of_valuation_le_one
  rw [map_mul, map_inv₀, show O.valuation (algebraMap _ L b) = 1 from
    valuation_eq_one_of_not_mem_centre K s O hK hs hb, inv_one, mul_one]
  exact valuation_coe_le_one K s O hK hs a

theorem valuationSubringAtPrime_primeOfValuationSubring (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) (hO : O ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime L (primeOfValuationSubring K s O hK hs hO) = O :=
  ValuationSubring.eq_of_le_of_ne_top _ (valuationSubringAtPrime_le K s O hK hs hO) hO

theorem exists_ofHeightOneSpectrum_eq (v : Place K L) (hs : s ∈ v.toValuationSubring) :
    ∃ 𝔭 : HeightOneSpectrum (chartRing K ({s} : Set L)),
      Place.ofHeightOneSpectrum (K := K) 𝔭 = v := by
  refine ⟨primeOfValuationSubring K s v.toValuationSubring v.algebraMap_mem' hs v.ne_top', ?_⟩
  apply Place.ext
  rw [Place.ofHeightOneSpectrum_toValuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact valuationSubringAtPrime_primeOfValuationSubring K s _ _ hs _

theorem mem_ofHeightOneSpectrum (𝔭 : HeightOneSpectrum (chartRing K ({s} : Set L))) :
    s ∈ (Place.ofHeightOneSpectrum (K := K) (F := L) 𝔭).toValuationSubring := by
  rw [Place.ofHeightOneSpectrum_toValuationSubring, Valuation.mem_valuationSubring_iff]
  exact 𝔭.valuation_le_one (K := L)
    (⟨s, subset_chartRing K ({s} : Set L) (Set.mem_singleton s)⟩ : chartRing K ({s} : Set L))

theorem ofHeightOneSpectrum_injective :
    Function.Injective
      (Place.ofHeightOneSpectrum (K := K) (F := L) (R := chartRing K ({s} : Set L))) := by
  intro 𝔭 𝔮 h
  have hv := congrArg Place.toValuationSubring h
  simp only [Place.ofHeightOneSpectrum_toValuationSubring] at hv
  have hequiv := (Valuation.isEquiv_iff_valuationSubring _ _).mpr hv
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
  exact hequiv.lt_one_iff_lt_one

def primeEquivChartPlaces : HeightOneSpectrum (chartRing K ({s} : Set L)) ≃ chartPlaces K s :=
  Equiv.ofBijective
    (fun 𝔭 => ⟨Place.ofHeightOneSpectrum (K := K) 𝔭, mem_ofHeightOneSpectrum K s 𝔭⟩)
    ⟨fun 𝔭 𝔮 h => ofHeightOneSpectrum_injective K s (congrArg Subtype.val h),
     fun v => by
      obtain ⟨𝔭, h𝔭⟩ := exists_ofHeightOneSpectrum_eq K s v.1 v.2
      exact ⟨𝔭, Subtype.ext h𝔭⟩⟩

@[simp] theorem coe_primeEquivChartPlaces (𝔭 : HeightOneSpectrum (chartRing K ({s} : Set L))) :
    (primeEquivChartPlaces K s 𝔭 : Place K L) = Place.ofHeightOneSpectrum (K := K) 𝔭 :=
  rfl

end Valuation

section InvertGenerator

variable {K}

theorem exists_pow_mul_mem_adjoin {S : Set L} {s : L} (hs : s ∈ S) (hs0 : s ≠ 0) {x : L}
    (hx : x ∈ Algebra.adjoin K (insert s⁻¹ S)) : ∃ n : ℕ, s ^ n * x ∈ Algebra.adjoin K S := by
  have hsA : s ∈ Algebra.adjoin K S := Algebra.subset_adjoin hs
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hs0]; exact one_mem _⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ a⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    have : s ^ (m + n) * (y + z) = s ^ n * (s ^ m * y) + s ^ m * (s ^ n * z) := by ring
    rw [this]
    exact add_mem (mul_mem (pow_mem hsA n) hm) (mul_mem (pow_mem hsA m) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    have : s ^ (m + n) * (y * z) = (s ^ m * y) * (s ^ n * z) := by ring
    rw [this]
    exact mul_mem hm hn

theorem exists_pow_mul_mem_chartRing {S : Set L} {s : L} (hs : s ∈ S) (hs0 : s ≠ 0) {x : L}
    (hx : x ∈ chartRing K (insert s⁻¹ S)) : ∃ n : ℕ, s ^ n * x ∈ chartRing K S := by
  classical
  obtain ⟨p, hmonic, hroot⟩ := (mem_chartRing_iff K).mp hx
  have hcoeff : ∀ i, ∃ n : ℕ, s ^ n * (p.coeff i : L) ∈ Algebra.adjoin K S :=
    fun i => exists_pow_mul_mem_adjoin hs hs0 (p.coeff i).2
  choose n hn using hcoeff
  set N : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), n i with hN
  have hnN : ∀ i ≤ p.natDegree, n i ≤ N := fun i hi =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  set q : L[X] := (p.map (algebraMap (Algebra.adjoin K (insert s⁻¹ S)) L)).scaleRoots (s ^ N)
    with hq
  have hqmonic : q.Monic := (Polynomial.monic_scaleRoots_iff _).mpr (hmonic.map _)
  have hqroot : q.eval (s ^ N * x) = 0 := by
    rw [hq, Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, hroot, mul_zero]
  have hqcoeff : ∀ i, q.coeff i ∈ Algebra.adjoin K S := by
    intro i
    rw [hq, Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hmonic.natDegree_map]
    by_cases hi : i < p.natDegree
    · have hle : n i ≤ N * (p.natDegree - i) := by
        calc n i ≤ N := hnN i hi.le
          _ = N * 1 := (mul_one N).symm
          _ ≤ N * (p.natDegree - i) := Nat.mul_le_mul_left N (Nat.one_le_iff_ne_zero.mpr (by omega))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have : (s ^ N) ^ (p.natDegree - i) = s ^ k * s ^ n i := by
        rw [← pow_mul, hk, pow_add, mul_comm]
      rw [this, Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply,
        show (p.coeff i : L) * (s ^ k * s ^ n i) = s ^ k * (s ^ n i * (p.coeff i : L)) by ring]
      exact mul_mem (pow_mem (Algebra.subset_adjoin hs) k) (hn i)
    · rcases (not_lt.mp hi).lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]
        exact zero_mem _
      · rw [← heq, hmonic.coeff_natDegree, map_one, one_mul, Nat.sub_self, pow_zero]
        exact one_mem _
  have hlifts : q ∈ Polynomial.lifts (algebraMap (Algebra.adjoin K S) L) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun i => ⟨⟨q.coeff i, hqcoeff i⟩, rfl⟩
  obtain ⟨q', hq'q, -, hq'monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hqmonic
  refine ⟨N, (mem_chartRing_iff K).mpr ⟨q', hq'monic, ?_⟩⟩
  rw [Polynomial.eval₂_eq_eval_map, hq'q, hqroot]

end InvertGenerator

end CurveModel

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort032

section Src_DotTwoDegreeMeasureDraft

open scoped BigOperators

namespace DotTwoDegreeMeasure

open DotTwoConvolutionGrid

abbrev Family := (n : ℕ) → MvPolynomial (Fin (n + 1)) ℚ

def Computes (D : Family) (δ : Polynomial ℤ → ℚ) : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ),
    MvPolynomial.eval (fun i => (a i : ℚ)) (D n) = δ (fromCoefficients a)

theorem exists_family_of_slices (d : ℕ) (δ : Polynomial ℤ → ℚ)
    (hs : ∀ (n : ℕ) (i : Fin (n + 1)) (a : Fin (n + 1) → ℤ),
      ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
        ∀ t : ℤ, P.eval (t : ℚ) = δ (fromCoefficients (Function.update a i t))) :
    ∃ D : Family, Computes D δ := by
  classical
  choose D hD using fun n : ℕ =>
    DotTwoSeparatePolynomialGrid.exists_eval_eq_of_separately_polynomial
      d (n + 1) (fun a => δ (fromCoefficients a)) (hs n)
  exact ⟨D, hD⟩

def pad {K : Type*} [Zero K] {m n : ℕ} (a : Fin (m + 1) → K) (i : Fin (n + 1)) : K :=
  if hi : i.val < m + 1 then a ⟨i.val, hi⟩ else 0

private theorem map_pad {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {m n : ℕ} (a : Fin (m + 1) → R) :
    (fun i : Fin (n + 1) => f ((pad a : Fin (n + 1) → R) i)) =
      pad (fun i => f (a i)) := by
  funext i
  by_cases hi : i.val < m + 1 <;> simp [pad, hi]

private theorem fromCoefficients_eq_ofFn {K : Type*} [Semiring K] [DecidableEq K]
    {n : ℕ} (a : Fin (n + 1) → K) :
    fromCoefficients a = Polynomial.ofFn (n + 1) a :=
  (Polynomial.ofFn_eq_sum_monomial a).symm

theorem fromCoefficients_pad {K : Type*} [Semiring K]
    {m n : ℕ} (hm : m ≤ n) (a : Fin (m + 1) → K) :
    fromCoefficients (pad a : Fin (n + 1) → K) = fromCoefficients a := by
  classical
  rw [fromCoefficients_eq_ofFn, fromCoefficients_eq_ofFn]
  ext k
  by_cases hn : k < n + 1
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
    by_cases hk : k < m + 1
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hk]
      simp only [pad, dite_eq_left hk]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
      simp only [pad, dite_eq_right hk]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn),
      Polynomial.ofFn_coeff_eq_zero_of_ge _
        (le_trans (Nat.succ_le_succ hm) (Nat.le_of_not_gt hn))]

theorem fromCoefficients_coeff {K : Type*} [Semiring K] {n : ℕ}
    (f : Polynomial K) (hf : f.natDegree ≤ n) :
    fromCoefficients (fun i : Fin (n + 1) => f.coeff i.val) = f := by
  classical
  rw [fromCoefficients_eq_ofFn]
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hf)

theorem natDegree_fromCoefficients_le {K : Type*} [Semiring K] {n : ℕ}
    (a : Fin (n + 1) → K) : (fromCoefficients a).natDegree ≤ n := by
  classical
  rw [fromCoefficients_eq_ofFn]
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) a)

theorem fromCoefficients_coefficientsMul {K : Type*} [Semiring K] {m n : ℕ}
    (a : Fin (m + 1) → K) (b : Fin (n + 1) → K) :
    fromCoefficients (coefficientsMul a b) = fromCoefficients a * fromCoefficients b := by
  rw [← fromCoefficients_coeff (fromCoefficients a * fromCoefficients b)
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_fromCoefficients_le a) (natDegree_fromCoefficients_le b)))]
  congr 1
  funext k
  exact (coeff_fromCoefficients_mul a b k).symm

theorem aeval_pad_eq (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    {m n : ℕ} (hm : m ≤ n) {K : Type*} [CommSemiring K] [Algebra ℚ K]
    (a : Fin (m + 1) → K) :
    MvPolynomial.aeval (pad a : Fin (n + 1) → K) (D n) = MvPolynomial.aeval a (D m) := by
  let μ : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℚ := pad MvPolynomial.X
  have hId : MvPolynomial.bind₁ μ (D n) = D m := by
    apply DotTwoSeparatePolynomialGrid.eq_of_eval_eq_on_progression 1 (by decide)
    intro x
    let v : Fin (m + 1) → ℤ := fun i => 1 + (x i : ℤ)
    change MvPolynomial.eval (progression 1 x) (MvPolynomial.bind₁ μ (D n)) =
      MvPolynomial.eval (progression 1 x) (D m)
    have hv : progression 1 x = fun i => (v i : ℚ) := by
      funext i
      simp [progression, v]
    rw [hv]
    simp only [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval (fun k =>
      MvPolynomial.eval (fun i => (v i : ℚ)) (μ k)) (D n) =
        MvPolynomial.eval (fun i => (v i : ℚ)) (D m)
    have hμ :
        (fun k => MvPolynomial.eval (fun i => (v i : ℚ)) (μ k)) =
          pad (fun i => (v i : ℚ)) := by
      simpa only [μ, MvPolynomial.eval_X] using
        (map_pad (n := n) (MvPolynomial.eval (fun i => (v i : ℚ))) MvPolynomial.X)
    have hc : (fun i : Fin (n + 1) => ((pad v : Fin (n + 1) → ℤ) i : ℚ)) =
        pad (fun i => (v i : ℚ)) := map_pad (Int.castRingHom ℚ) v
    rw [hμ, ← hc, hD n (pad v), hD m v,
      fromCoefficients_pad hm v]
  have hμ : (fun k => MvPolynomial.aeval a (μ k)) = pad a := by
    funext k
    by_cases hk : k.val < m + 1 <;> simp [μ, pad, hk]
  rw [← hμ, ← MvPolynomial.aeval_bind₁ a μ (D n), hId]

noncomputable def measure {K : Type*} [CommSemiring K] [Algebra ℚ K]
    (D : Family) (f : Polynomial K) : K :=
  MvPolynomial.aeval (fun i : Fin (f.natDegree + 1) => f.coeff i.val) (D f.natDegree)

theorem measure_eq_at (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    {K : Type*} [CommSemiring K] [Algebra ℚ K] (f : Polynomial K)
    (n : ℕ) (hn : f.natDegree ≤ n) :
    measure D f = MvPolynomial.aeval (fun i : Fin (n + 1) => f.coeff i.val) (D n) := by
  have hp : (pad (fun i : Fin (f.natDegree + 1) => f.coeff i.val) : Fin (n + 1) → K) =
      fun i => f.coeff i.val := by
    funext i
    by_cases hi : i.val < f.natDegree + 1
    · simp only [pad, dite_eq_left hi]
    · rw [pad, dite_eq_right hi, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.le_of_not_gt hi)]
  rw [← hp, aeval_pad_eq D hD hn]
  rfl

theorem aeval_int_coeff (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    {K : Type*} [CommRing K] [Algebra ℚ K] (f : Polynomial ℤ)
    (n : ℕ) (hn : f.natDegree ≤ n) :
    MvPolynomial.aeval (fun i : Fin (n + 1) => ((f.coeff i.val : ℤ) : K)) (D n) =
      algebraMap ℚ K (δ f) := by
  have hv := MvPolynomial.comp_aeval_apply
    (fun i : Fin (n + 1) => (f.coeff i.val : ℚ)) (Algebra.ofId ℚ K) (D n)
  rw [MvPolynomial.aeval_eq_eval, hD n, fromCoefficients_coeff f hn] at hv
  simpa only [Algebra.ofId_apply, map_intCast] using hv.symm

def progressionInt {σ : Type*} (q : ℕ) (a : σ → ℕ) : σ → ℤ :=
  fun i => 1 + (q : ℤ) * (a i : ℤ)

private theorem map_coefficientsMul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {m n : ℕ} (a : Fin (m + 1) → R) (b : Fin (n + 1) → R) :
    (fun k => f (coefficientsMul a b k)) = coefficientsMul (f ∘ a) (f ∘ b) := by
  classical
  funext k
  simp only [coefficientsMul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : i.val + j.val = k.val <;> simp [hij]

def MultiplicativeOnGrid (q : ℕ) (δ : Polynomial ℤ → ℚ) : Prop :=
  ∀ (m n : ℕ) (x : Fin (m + 1) → ℕ) (y : Fin (n + 1) → ℕ),
    δ (fromCoefficients (progressionInt q x) * fromCoefficients (progressionInt q y)) =
      δ (fromCoefficients (progressionInt q x)) * δ (fromCoefficients (progressionInt q y))

theorem multiplicativeOnGrid_of_pos_coprime (q : ℕ) (δ : Polynomial ℤ → ℚ)
    (hmul : ∀ (f g : Polynomial ℤ) (a b : ℕ), f.coeff 0 = (a : ℤ) →
      g.coeff 0 = (b : ℤ) → 0 < a → 0 < b → a.Coprime q → b.Coprime q →
      δ (f * g) = δ f * δ g) :
    MultiplicativeOnGrid q δ := by
  intro m n x y
  have hcoeff {k : ℕ} (z : Fin (k + 1) → ℕ) :
      (fromCoefficients (progressionInt q z)).coeff 0 = ((1 + q * z 0 : ℕ) : ℤ) := by
    rw [fromCoefficients_eq_ofFn, Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.succ_pos k)]
    simp [progressionInt]
  refine hmul _ _ (1 + q * x 0) (1 + q * y 0) (hcoeff x) (hcoeff y)
    (Nat.add_pos_left Nat.one_pos _) (Nat.add_pos_left Nat.one_pos _) ?_ ?_
  · exact (Nat.coprime_add_mul_left_left 1 q (x 0)).2 (Nat.coprime_one_left q)
  · exact (Nat.coprime_add_mul_left_left 1 q (y 0)).2 (Nat.coprime_one_left q)

theorem measure_mul (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    (q : ℕ) (hq : 0 < q) (hδ : MultiplicativeOnGrid q δ)
    {K : Type*} [CommSemiring K] [Algebra ℚ K] (f g : Polynomial K) :
    measure D (f * g) = measure D f * measure D g := by
  let m := f.natDegree
  let n := g.natDegree
  let a : Fin (m + 1) → K := fun i => f.coeff i.val
  let b : Fin (n + 1) → K := fun i => g.coeff i.val
  have ha : fromCoefficients a = f := fromCoefficients_coeff f le_rfl
  have hb : fromCoefficients b = g := fromCoefficients_coeff g le_rfl
  have hfg : (fun k : Fin (m + n + 1) => (f * g).coeff k.val) = coefficientsMul a b := by
    funext k
    simpa only [ha, hb] using coeff_fromCoefficients_mul a b k
  rw [measure_eq_at D hD (f * g) (m + n) Polynomial.natDegree_mul_le, hfg]
  change MvPolynomial.aeval (coefficientsMul a b) (D (m + n)) =
    MvPolynomial.aeval a (D m) * MvPolynomial.aeval b (D n)
  refine aeval_coefficientsMul_eq_mul_of_grid q hq (D m) (D n) (D (m + n)) ?_ a b
  intro x y
  have hx : progression q x = fun i => (progressionInt q x i : ℚ) := by
    funext i
    simp [progression, progressionInt]
  have hy : progression q y = fun i => (progressionInt q y i : ℚ) := by
    funext i
    simp [progression, progressionInt]
  have hc : (fun k : Fin (m + n + 1) =>
      ((coefficientsMul (progressionInt q x) (progressionInt q y) k : ℤ) : ℚ)) =
        coefficientsMul (fun i => (progressionInt q x i : ℚ))
          (fun i => (progressionInt q y i : ℚ)) :=
    map_coefficientsMul (Int.castRingHom ℚ) (progressionInt q x) (progressionInt q y)
  rw [hx, hy, ← hc, hD (m + n), hD m, hD n,
    fromCoefficients_coefficientsMul]
  exact hδ m n x y

noncomputable def measureHom (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    (q : ℕ) (hq : 0 < q) (hδ : MultiplicativeOnGrid q δ) (h1 : δ 1 = 1)
    (K : Type*) [CommRing K] [Algebra ℚ K] : Polynomial K →* K where
  toFun := measure D
  map_one' := by
    rw [measure_eq_at D hD (1 : Polynomial K) 0 (by simp)]
    have he := aeval_int_coeff (K := K) D hD (1 : Polynomial ℤ) 0 (by simp)
    simpa [h1, Polynomial.coeff_one] using he
  map_mul' := measure_mul D hD q hq hδ

private noncomputable def lineTuple : Fin 2 → Polynomial ℚ :=
  Fin.cons (-Polynomial.X) (fun _ : Fin 1 => 1)

private theorem aeval_lineTuple {K : Type*} [CommRing K] [Algebra ℚ K] (b : K) :
    (fun i => Polynomial.aeval b (lineTuple i)) =
      fun i : Fin 2 => (Polynomial.X - Polynomial.C b).coeff i.val := by
  funext i
  fin_cases i <;> simp [lineTuple]

theorem measure_eq_resultant_slice (D : Family) {δ : Polynomial ℤ → ℚ} (hD : Computes D δ)
    (q : ℕ) (hq : 0 < q) (P : Polynomial ℚ)
    (hP : ∀ j : ℕ, δ (Polynomial.X - Polynomial.C ((1 + q * j : ℕ) : ℤ)) =
      P.eval ((1 + q * j : ℕ) : ℚ))
    {K : Type*} [CommRing K] [Algebra ℚ K] (b : K) :
    measure D (Polynomial.X - Polynomial.C b) = Polynomial.aeval b P := by
  let L : Polynomial ℚ := MvPolynomial.aeval lineTuple (D 1)
  let v : ℕ → ℚ := fun j => ((1 + q * j : ℕ) : ℚ)
  have hv : Function.Injective v := by
    intro i j hij
    have h' : 1 + q * i = 1 + q * j := Nat.cast_injective hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h')
  have hL : L = P := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hv).mono ?_
    rintro _ ⟨j, rfl⟩
    change L.eval (v j) = P.eval (v j)
    have he := MvPolynomial.comp_aeval_apply lineTuple (Polynomial.aeval (v j)) (D 1)
    have hd : (Polynomial.X - Polynomial.C ((1 + q * j : ℕ) : ℤ)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le _
    have hc :
        (fun i : Fin 2 => (Polynomial.X - Polynomial.C (v j)).coeff i.val) =
          (fun i => (((Polynomial.X - Polynomial.C ((1 + q * j : ℕ) : ℤ)).coeff i.val : ℤ) : ℚ)) := by
      have hh : (Polynomial.X - Polynomial.C (v j) : Polynomial ℚ) =
          (Polynomial.X - Polynomial.C ((1 + q * j : ℕ) : ℤ)).map (Int.castRingHom ℚ) := by
        simp [v]
      funext i
      rw [hh, Polynomial.coeff_map]
      rfl
    rw [aeval_lineTuple (v j), hc, aeval_int_coeff D hD _ 1 hd, hP j] at he
    simpa [L, v, Polynomial.coe_aeval_eq_eval] using he
  have he := MvPolynomial.comp_aeval_apply lineTuple (Polynomial.aeval b) (D 1)
  rw [aeval_lineTuple b] at he
  rw [measure_eq_at D hD _ 1 (Polynomial.natDegree_X_sub_C_le b), ← he]
  exact congrArg (Polynomial.aeval b) hL

theorem measure_line_of_integer_degree_polynomial (D : Family) {δ : Polynomial ℤ → ℚ}
    (hD : Computes D δ) (q : ℕ) (hq : 0 < q) (P : Polynomial ℤ)
    (hP : ∀ j : ℕ, δ (Polynomial.X - Polynomial.C ((1 + q * j : ℕ) : ℤ)) =
      ((P.eval ((1 + q * j : ℕ) : ℤ) : ℤ) : ℚ))
    {K : Type*} [CommRing K] [Algebra ℚ K] (b : K) :
    measure D (Polynomial.X - Polynomial.C b) =
      Polynomial.aeval b (P.map (Int.castRingHom ℚ)) := by
  refine measure_eq_resultant_slice D hD q hq (P.map (Int.castRingHom ℚ)) ?_ b
  intro j
  rw [hP j]
  have hv : (Int.castRingHom ℚ) ((1 + q * j : ℕ) : ℤ) = ((1 + q * j : ℕ) : ℚ) := by
    change (((1 + q * j : ℕ) : ℤ) : ℚ) = ((1 + q * j : ℕ) : ℚ)
    exact Int.cast_natCast _
  calc
    _ = (Int.castRingHom ℚ) (P.eval ((1 + q * j : ℕ) : ℤ)) := rfl
    _ = (P.map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) ((1 + q * j : ℕ) : ℤ)) :=
      (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) ((1 + q * j : ℕ) : ℤ)).symm
    _ = _ := by rw [hv]

end DotTwoDegreeMeasure

end Src_DotTwoDegreeMeasureDraft

section Src_DotTwoImageNYLL04

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory NeronModelInfra

open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian

def overHomEquivSchemeHomOver {R : Type u} [CommRing R] {A : Scheme.{u}}
    (T : Over (Spec (CommRingCat.of R))) (f : A ⟶ Spec (CommRingCat.of R)) :
    (T ⟶ Over.mk f) ≃ SchemeHomOver T.hom f where
  toFun φ := ⟨φ.left, Over.w φ⟩
  invFun x := Over.homMk x.1 x.2
  left_inv φ := Over.homMk_eta φ _
  right_inv _ := Subtype.ext rfl
@[simp]
theorem overHomEquivSchemeHomOver_apply_coe {R : Type u} [CommRing R] {A : Scheme.{u}}
    (T : Over (Spec (CommRingCat.of R))) (f : A ⟶ Spec (CommRingCat.of R))
    (φ : T ⟶ Over.mk f) : (overHomEquivSchemeHomOver T f φ).1 = φ.left :=
  rfl
@[simp]
theorem overHomEquivSchemeHomOver_symm_apply_left {R : Type u} [CommRing R] {A : Scheme.{u}}
    (T : Over (Spec (CommRingCat.of R))) (f : A ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver T.hom f) : ((overHomEquivSchemeHomOver T f).symm x).left = x.1 :=
  rfl

theorem overHomEquivSchemeHomOver_mk_apply {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (h : Over.mk t ⟶ Over.mk f) :
    overHomEquivSchemeHomOver (Over.mk t) f h = overHomToSchemeHomOver h :=
  rfl

theorem overHomEquivSchemeHomOver_mk_symm_apply {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    (overHomEquivSchemeHomOver (Over.mk t) f).symm x = schemeHomOverToOverHom x :=
  rfl

theorem overHomToSchemeHomOver_injective {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} :
    Function.Injective
      (overHomToSchemeHomOver : (Over.mk t ⟶ Over.mk f) → SchemeHomOver t f) := by
  exact (schemeHomOverEquivOverHom t f).symm.injective

def relativeGroupLawOfGrpObj (R : Type u) [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) [GrpObj (Over.mk f)] : RelativeGroupLaw R f where
  mul {T} t x y :=
    overHomToSchemeHomOver (schemeHomOverToOverHom x * schemeHomOverToOverHom y)
  one {T} t := overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f)
  inv {T} t x := overHomToSchemeHomOver (schemeHomOverToOverHom x)⁻¹
  mul_assoc {T} t x y z := by
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]
    rw [mul_assoc]
  one_mul {T} t x := by
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]
    rw [one_mul, overHomToSchemeHomOver_schemeHomOverToOverHom]
  mul_one {T} t x := by
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]
    rw [mul_one, overHomToSchemeHomOver_schemeHomOverToOverHom]
  inv_mul_cancel {T} t x := by
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]
    rw [inv_mul_cancel]
  mul_natural {T T'} t t' ψ hψ x y := by
    have key : ∀ z : SchemeHomOver t f,
        schemeHomOverComp ψ hψ z =
          overHomToSchemeHomOver
            ((Over.homMk ψ hψ : Over.mk t' ⟶ Over.mk t) ≫
              schemeHomOverToOverHom z) := by
      intro z
      apply Subtype.ext
      simp only [schemeHomOverComp_coe, overHomToSchemeHomOver_coe, Over.comp_left,
        Over.homMk_left, schemeHomOverToOverHom_left]
    rw [key, key, key]
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]
    rw [MonObj.comp_mul]
@[simp]
theorem relativeGroupLawOfGrpObj_mul {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).mul t x y =
      overHomToSchemeHomOver (schemeHomOverToOverHom x * schemeHomOverToOverHom y) :=
  rfl
@[simp]
theorem relativeGroupLawOfGrpObj_one {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    (relativeGroupLawOfGrpObj R f).one t =
      overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f) :=
  rfl
@[simp]
theorem relativeGroupLawOfGrpObj_inv {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).inv t x =
      overHomToSchemeHomOver (schemeHomOverToOverHom x)⁻¹ :=
  rfl

def RelativeGroupLaw.yonedaGrpObjPresheaf {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := @GrpCat.of (SchemeHomOver T.unop.hom f) (G.pointGroup T.unop.hom)
  map {S T} χ :=
    letI := G.pointGroup S.unop.hom
    letI := G.pointGroup T.unop.hom
    GrpCat.ofHom
      { toFun := fun x => schemeHomOverComp χ.unop.left (Over.w χ.unop) x
        map_one' := G.one_natural _ _ _ _
        map_mul' := fun x y => G.mul_natural _ _ _ _ x y }
  map_id S := by
    let := G.pointGroup S.unop.hom
    refine GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext ?_)
    change (𝟙 S.unop.left) ≫ x.1 = x.1
    exact Category.id_comp x.1
  map_comp {S T U} χ χ' := by
    let := G.pointGroup S.unop.hom
    let := G.pointGroup T.unop.hom
    let := G.pointGroup U.unop.hom
    refine GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext ?_)
    change (χ'.unop.left ≫ χ.unop.left) ≫ x.1 =
      χ'.unop.left ≫ (χ.unop.left ≫ x.1)
    exact Category.assoc χ'.unop.left χ.unop.left x.1

def RelativeGroupLaw.overMkRepresentableBy {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    (G.yonedaGrpObjPresheaf ⋙ forget GrpCat).RepresentableBy (Over.mk f) where
  homEquiv {T} := overHomEquivSchemeHomOver T f
  homEquiv_comp _ _ := Subtype.ext rfl

abbrev RelativeGroupLaw.grpObjOverMk {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) : GrpObj (Over.mk f) :=
  GrpObj.ofRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf G.overMkRepresentableBy

theorem RelativeGroupLaw.overHomToSchemeHomOver_mul {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (a b : Over.mk t ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver (a * b) =
      G.mul t (overHomToSchemeHomOver a) (overHomToSchemeHomOver b) := by
  intro sharedOwner1
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op (Over.mk t))).hom.map_mul a b

theorem RelativeGroupLaw.overHomToSchemeHomOver_one {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f) = G.one t := by
  intro sharedOwner1
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op (Over.mk t))).hom.map_one

theorem RelativeGroupLaw.overHomToSchemeHomOver_inv {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (a : Over.mk t ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver a⁻¹ = G.inv t (overHomToSchemeHomOver a) := by
  intro sharedOwner1
  let := G.pointGroup t
  exact map_inv ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op (Over.mk t))).hom a

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_mul {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
    (T : Over (Spec (CommRingCat.of R))) (a b : T ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f (a * b) =
      G.mul T.hom (overHomEquivSchemeHomOver T f a) (overHomEquivSchemeHomOver T f b) := by
  intro sharedOwner1
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op T)).hom.map_mul a b

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_one {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
    (T : Over (Spec (CommRingCat.of R))) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f (1 : T ⟶ Over.mk f) = G.one T.hom := by
  intro sharedOwner1
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op T)).hom.map_one

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_inv {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
    (T : Over (Spec (CommRingCat.of R))) (a : T ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f a⁻¹ = G.inv T.hom (overHomEquivSchemeHomOver T f a) := by
  intro sharedOwner1
  let := G.pointGroup T.hom
  exact map_inv ((yonedaGrpObjIsoOfRepresentableBy (Over.mk f) G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op T)).hom a

theorem RelativeGroupLaw.grpObjOverMk_mul_eq {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f μ[Over.mk f] =
      G.mul (Over.mk f ⊗ Over.mk f).hom
        (overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f (fst (Over.mk f) (Over.mk f)))
        (overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f (snd (Over.mk f) (Over.mk f))) := by
  intro sharedOwner1
  rw [MonObj.mul_eq_mul]
  exact G.overHomEquivSchemeHomOver_mul (Over.mk f ⊗ Over.mk f)
    (fst (Over.mk f) (Over.mk f)) (snd (Over.mk f) (Over.mk f))

theorem RelativeGroupLaw.grpObjOverMk_one_eq {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (𝟙_ (Over (Spec (CommRingCat.of R)))) f η[Over.mk f] =
      G.one (𝟙_ (Over (Spec (CommRingCat.of R)))).hom := by
  intro sharedOwner1
  rw [MonObj.one_eq_one]
  exact G.overHomEquivSchemeHomOver_one (𝟙_ (Over (Spec (CommRingCat.of R))))

theorem RelativeGroupLaw.grpObjOverMk_inv_eq {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (Over.mk f) f ι[Over.mk f] =
      G.inv (Over.mk f).hom (overHomEquivSchemeHomOver (Over.mk f) f (𝟙 (Over.mk f))) := by
  intro sharedOwner1
  rw [GrpObj.inv_eq_inv]
  exact G.overHomEquivSchemeHomOver_inv (Over.mk f) (𝟙 (Over.mk f))

theorem relativeGroupLawOfGrpObj_grpObjOverMk_mul {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).mul t x y = G.mul t x y := by
  intro sharedOwner1
  have h := G.overHomToSchemeHomOver_mul t (schemeHomOverToOverHom x)
    (schemeHomOverToOverHom y)
  simpa using h

theorem relativeGroupLawOfGrpObj_grpObjOverMk_one {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).one t = G.one t := by
  intro sharedOwner1
  exact G.overHomToSchemeHomOver_one t

theorem relativeGroupLawOfGrpObj_grpObjOverMk_inv {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).inv t x = G.inv t x := by
  intro sharedOwner1
  have h := G.overHomToSchemeHomOver_inv t (schemeHomOverToOverHom x)
  simpa using h

theorem relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)]
    (h : IsCommMonObj (Over.mk f)) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x := by
  have := (isCommMonObj_iff_isMulCommutative (Over.mk f)).mp h (Over.mk t)
  change overHomToSchemeHomOver (schemeHomOverToOverHom x * schemeHomOverToOverHom y) =
    overHomToSchemeHomOver (schemeHomOverToOverHom y * schemeHomOverToOverHom x)
  rw [mul_comm]

theorem isCommMonObj_of_relativeGroupLawOfGrpObj_comm {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)]
    (hc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x) :
    IsCommMonObj (Over.mk f) := by
  rw [isCommMonObj_iff_isMulCommutative]
  intro X
  constructor
  constructor
  intro a b
  have h := hc X.hom (overHomToSchemeHomOver a) (overHomToSchemeHomOver b)
  change a * b = b * a
  simp only [relativeGroupLawOfGrpObj_mul, schemeHomOverToOverHom_overHomToSchemeHomOver] at h
  exact overHomToSchemeHomOver_injective h

theorem isCommMonObj_iff_relativeGroupLawOfGrpObj_comm {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} [GrpObj (Over.mk f)] :
    IsCommMonObj (Over.mk f) ↔
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
        (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x :=
  ⟨fun h _ _ x y => relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj h _ x y,
    fun hc => isCommMonObj_of_relativeGroupLawOfGrpObj_comm fun t x y => hc t x y⟩

theorem RelativeGroupLaw.isCommMonObj_grpObjOverMk_iff_mul_comm {R : Type u} [CommRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    (letI := G.grpObjOverMk; IsCommMonObj (Over.mk f)) ↔
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
        G.mul t x y = G.mul t y x := by
  let := G.grpObjOverMk
  constructor
  · intro h T t x y
    rw [← relativeGroupLawOfGrpObj_grpObjOverMk_mul G t x y,
      ← relativeGroupLawOfGrpObj_grpObjOverMk_mul G t y x]
    exact relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj h t x y
  · intro hc
    rw [isCommMonObj_iff_isMulCommutative]
    intro X
    constructor
    constructor
    intro a b
    apply (overHomEquivSchemeHomOver X f).injective
    rw [G.overHomEquivSchemeHomOver_mul X a b, G.overHomEquivSchemeHomOver_mul X b a]
    exact hc X.hom _ _

theorem RelativeGroupLaw.mul_comm_of_isProper_of_geometricallyIntegral {K : Type u} [Field K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [GeometricallyIntegral f]
    (G : RelativeGroupLaw K f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t f) :
    G.mul t x y = G.mul t y x := by
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f).hom := ‹GeometricallyIntegral f›
  let := G.grpObjOverMk
  have hcomm : IsCommMonObj (Over.mk f) :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  exact G.isCommMonObj_grpObjOverMk_iff_mul_comm.mp hcomm t x y

end GoodReductionJacobian

end

end Src_DotTwoImageNYLL04

section Src_DotTwoNYLL04

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace R1NeronObjE7

open AlgebraicGeometry CategoryTheory RingHom

section descend

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}

theorem appLE_basicOpen_basicOpen
    (hPa : StableUnderCompositionWithLocalizationAwayTarget P) (hPl : LocalizationAwayPreserves P)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 ≤ f ⁻¹ᵁ U.1) (h : P (f.appLE U V e).hom)
    (r : Γ(Y, U)) (s : Γ(X, X.basicOpen (f.appLE U V e r)))
    (e' : X.basicOpen s ≤ f ⁻¹ᵁ Y.basicOpen r) :
    P (f.appLE (Y.basicOpen r) (X.basicOpen s) e').hom :=
  AlgebraicGeometry.SmoothDimensionCharts.appLE_basicOpen_basicOpen
    (P := P) hPa hPl f U V e h r s e'

end descend

theorem eq_of_isStandardSmoothOfRelativeDimension_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {n n' : ℕ}
    (U : Y.affineOpens) (V : X.affineOpens) (hx : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n)
    (U' : Y.affineOpens) (V' : X.affineOpens) (hx' : x ∈ V'.1) (e' : V'.1 ≤ f ⁻¹ᵁ U'.1)
    (h' : (f.appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension n') : n = n' :=
  AlgebraicGeometry.SmoothDimensionCharts.eq_of_isStandardSmoothOfRelativeDimension_appLE
    f x U V hx e h U' V' hx' e' h'

theorem exists_chart {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n :=
  AlgebraicGeometry.SmoothDimensionCharts.exists_chart f x

end R1NeronObjE7

noncomputable section

namespace P2mSmoothDim

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingHom

def HasChart {X Y : Scheme.{u}} (n : ℕ) (f : X ⟶ Y) (x : X) : Prop :=
  ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1),
    (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n

theorem HasChart.unique {X Y : Scheme.{u}} {n m : ℕ} {f : X ⟶ Y} {x : X}
    (h : HasChart n f x) (h' : HasChart m f x) : n = m := by
  obtain ⟨U, V, hx, e, h⟩ := h
  obtain ⟨U', V', hx', e', h'⟩ := h'
  exact R1NeronObjE7.eq_of_isStandardSmoothOfRelativeDimension_appLE f x U V hx e h U' V' hx' e' h'

theorem HasChart.of_smoothOfRelativeDimension {X Y : Scheme.{u}} (n : ℕ) (f : X ⟶ Y)
    [SmoothOfRelativeDimension n f] (x : X) : HasChart n f x := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hx, e, h⟩

theorem exists_hasChart {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) : ∃ n, HasChart n f x :=
  by
  obtain ⟨n, U, V, hx, e, h⟩ := R1NeronObjE7.exists_chart f x
  exact ⟨n, U, V, hx, e, h⟩

theorem HasChart.of_comp_isOpenImmersion {W X Y : Scheme.{u}} {n : ℕ} (j : W ⟶ X) [IsOpenImmersion
  j]
    (g : X ⟶ Y) {w : W} (h : HasChart n (j ≫ g) w) : HasChart n g (j.base w) := by
  obtain ⟨U, V, hw, e, h⟩ := h
  let V' : X.affineOpens := ⟨j ''ᵁ V.1, V.2.image_of_isOpenImmersion j⟩
  have hw' : j.base w ∈ V'.1 := ⟨w, hw, rfl⟩
  have e' : V'.1 ≤ g ⁻¹ᵁ U.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact e hv
  have key : (j ≫ g).appLE U V e = g.appLE U V'.1 e' ≫ (j.appIso V.1).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  refine ⟨U, V', hw', e', ?_⟩
  rw [key] at h
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).cancel_right_isIso _ _
    |>.mp h

theorem HasChart.snd {X : Scheme.{u}} {S : Scheme.{u}} {n : ℕ} (f : X ⟶ S)
    {w : ↑(pullback f f)} (h : HasChart n f ((pullback.fst f f).base w)) :
    HasChart n (pullback.snd f f) w := by
  obtain ⟨U, V, hw, e, h⟩ := h
  have : IsAffine U.1 := U.2
  have : IsAffine V.1 := V.2
  have hloc : (Locally (IsStandardSmoothOfRelativeDimension n)) (f.resLE U.1 V.1 e).appTop.hom := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    refine ((locally_respectsIso isStandardSmoothOfRelativeDimension_respectsIso).cancel_left_isIso
      _ _).mpr ?_
    refine ((locally_respectsIso
      isStandardSmoothOfRelativeDimension_respectsIso).cancel_right_isIso _ _).mpr ?_
    exact locally_of isStandardSmoothOfRelativeDimension_respectsIso _ h
  have hres : SmoothOfRelativeDimension n (f.resLE U.1 V.1 e) :=
    (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mpr hloc
  have hcomp : SmoothOfRelativeDimension (n + 0) (f.resLE U.1 V.1 e ≫ U.1.ι) := inferInstance
  have hVf : SmoothOfRelativeDimension n (V.1.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι]
    exact hcomp
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (g : X ⟶ Y) => SmoothOfRelativeDimension n g) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  have hg₂ : SmoothOfRelativeDimension n (pullback.snd (V.1.ι ≫ f) f) :=
    hbc.of_isPullback (IsPullback.of_hasPullback (V.1.ι ≫ f) f) hVf
  let j : pullback (V.1.ι ≫ f) f ⟶ pullback f f :=
    (pullbackRightPullbackFstIso f f V.1.ι).inv ≫ pullback.snd V.1.ι (pullback.fst f f)
  have hj : j ≫ pullback.snd f f = pullback.snd (V.1.ι ≫ f) f := by
    simp only [j, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]
  have hwr : w ∈ Set.range (pullback.snd V.1.ι (pullback.fst f f)).base := by
    rw [IsOpenImmersion.range_pullbackSnd]
    change (pullback.fst f f).base w ∈ V.1.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]
    exact hw
  obtain ⟨w₁, hw₁⟩ := hwr
  let w₂ : ↑(pullback (V.1.ι ≫ f) f) := (pullbackRightPullbackFstIso f f V.1.ι).hom.base w₁
  have hjw : j.base w₂ = w := by
    change ((pullbackRightPullbackFstIso f f V.1.ι).hom ≫ j).base w₁ = w
    simp only [j, Iso.hom_inv_id_assoc]
    exact hw₁
  have h2 : HasChart n (j ≫ pullback.snd f f) w₂ := by
    rw [hj]
    have := hg₂
    exact HasChart.of_smoothOfRelativeDimension n _ w₂
  rw [← hjw]
  exact h2.of_comp_isOpenImmersion j (pullback.snd f f)

section Translation

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  (G : RelativeGroupLaw R f)

abbrev tt (f : X ⟶ Spec (CommRingCat.of R)) : pullback f f ⟶ Spec (CommRingCat.of R) :=
  pullback.fst f f ≫ f

def pa (f : X ⟶ Spec (CommRingCat.of R)) : SchemeHomOver (tt f) f := ⟨pullback.fst f f, rfl⟩

def pb (f : X ⟶ Spec (CommRingCat.of R)) : SchemeHomOver (tt f) f := ⟨pullback.snd f f,
  pullback.condition.symm⟩

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec
  (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  let := G.pointGroup t'
  have h1 : G.mul t' (schemeHomOverComp ψ hψ (G.inv t x)) (schemeHomOverComp ψ hψ x) = G.one t' :=
    by
    rw [← G.mul_natural t t' ψ hψ, G.inv_mul_cancel, G.one_natural]
  have h2 : (schemeHomOverComp ψ hψ (G.inv t x) : SchemeHomOver t' f) * schemeHomOverComp ψ hψ x =
    1 := h1
  exact eq_inv_of_mul_eq_one_left h2

def sigmaHom : pullback f f ⟶ pullback f f :=
  pullback.lift (G.mul (tt f) (pa f) (G.inv (tt f) (pb f))).1 (pullback.snd f f)
    (by rw [(G.mul (tt f) (pa f) (G.inv (tt f) (pb f))).2]; exact pullback.condition)

def sigmaInv : pullback f f ⟶ pullback f f :=
  pullback.lift (G.mul (tt f) (pa f) (pb f)).1 (pullback.snd f f)
    (by rw [(G.mul (tt f) (pa f) (pb f)).2]; exact pullback.condition)

theorem sigmaHom_tt : sigmaHom G ≫ tt f = tt f := by
  change sigmaHom G ≫ pullback.fst f f ≫ f = tt f
  rw [sigmaHom, pullback.lift_fst_assoc]
  exact (G.mul (tt f) (pa f) (G.inv (tt f) (pb f))).2

theorem sigmaInv_tt : sigmaInv G ≫ tt f = tt f := by
  change sigmaInv G ≫ pullback.fst f f ≫ f = tt f
  rw [sigmaInv, pullback.lift_fst_assoc]
  exact (G.mul (tt f) (pa f) (pb f)).2

theorem comp_sigmaHom_pa : schemeHomOverComp (sigmaHom G) (sigmaHom_tt G) (pa f) =
    G.mul (tt f) (pa f) (G.inv (tt f) (pb f)) :=
  Subtype.ext (pullback.lift_fst _ _ _)

theorem comp_sigmaHom_pb : schemeHomOverComp (sigmaHom G) (sigmaHom_tt G) (pb f) = pb f :=
  Subtype.ext (pullback.lift_snd _ _ _)

theorem comp_sigmaInv_pa : schemeHomOverComp (sigmaInv G) (sigmaInv_tt G) (pa f) =
    G.mul (tt f) (pa f) (pb f) :=
  Subtype.ext (pullback.lift_fst _ _ _)

theorem comp_sigmaInv_pb : schemeHomOverComp (sigmaInv G) (sigmaInv_tt G) (pb f) = pb f :=
  Subtype.ext (pullback.lift_snd _ _ _)

theorem sigmaHom_sigmaInv : sigmaHom G ≫ sigmaInv G = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sigmaInv, pullback.lift_fst, Category.id_comp]
    have h := congrArg Subtype.val (G.mul_natural (tt f) (tt f) (sigmaHom G) (sigmaHom_tt G) (pa f)
      (pb f))
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at h
    rw [h, comp_sigmaHom_pa, comp_sigmaHom_pb, G.mul_assoc, G.inv_mul_cancel, G.mul_one]
    rfl
  · rw [Category.assoc, sigmaInv, pullback.lift_snd, sigmaHom, pullback.lift_snd, Category.id_comp]

theorem sigmaInv_sigmaHom : sigmaInv G ≫ sigmaHom G = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sigmaHom, pullback.lift_fst, Category.id_comp]
    have h := congrArg Subtype.val
      (G.mul_natural (tt f) (tt f) (sigmaInv G) (sigmaInv_tt G) (pa f) (G.inv (tt f) (pb f)))
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at h
    rw [h, comp_sigmaInv_pa, inv_natural, comp_sigmaInv_pb, G.mul_assoc, G.mul_inv_cancel,
      G.mul_one]
    rfl
  · rw [Category.assoc, sigmaHom, pullback.lift_snd, sigmaInv, pullback.lift_snd, Category.id_comp]

def sigma : pullback f f ≅ pullback f f where
  hom := sigmaHom G
  inv := sigmaInv G
  hom_inv_id := sigmaHom_sigmaInv G
  inv_hom_id := sigmaInv_sigmaHom G

theorem sigma_inv_snd : (sigma G).inv ≫ pullback.snd f f = pullback.snd f f :=
  pullback.lift_snd _ _ _

def delta (f : X ⟶ Spec (CommRingCat.of R)) : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl

theorem delta_tt : delta f ≫ tt f = f := by
  change delta f ≫ pullback.fst f f ≫ f = f
  rw [delta, pullback.lift_fst_assoc, Category.id_comp]

theorem delta_sigmaHom_fst : delta f ≫ sigmaHom G ≫ pullback.fst f f = f ≫ (G.one (𝟙 _)).1 := by
  rw [sigmaHom, pullback.lift_fst]
  have h := congrArg Subtype.val
    (G.mul_natural (tt f) f (delta f) (delta_tt) (pa f) (G.inv (tt f) (pb f)))
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at h
  rw [h, inv_natural]
  have ha : schemeHomOverComp (delta f) delta_tt (pa f) = schemeHomOverComp (delta f) delta_tt (pb
    f) := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, pa, pb, delta, pullback.lift_fst,
      pullback.lift_snd]
  rw [ha, G.mul_inv_cancel, ← G.one_natural (𝟙 _) f f (Category.comp_id f)]
  rfl

end Translation

theorem main {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {f : X ⟶ Spec
  (CommRingCat.of R)}
    [Smooth f] (G : RelativeGroupLaw R f) : ∃ d : ℕ, SmoothOfRelativeDimension d f := by
  let e : Spec (CommRingCat.of R) ⟶ X := (G.one (𝟙 _)).1
  let x₀ : ↑(Spec (CommRingCat.of R)) := IsLocalRing.closedPoint R
  obtain ⟨n, U₀, V₀, hx₀, e₀, h₀⟩ := R1NeronObjE7.exists_chart f (e.base x₀)
  have hunit : ∀ y : ↑(Spec (CommRingCat.of R)), HasChart n f (e.base y) := by
    intro y
    have hy : e.base y ⤳ e.base x₀ := (IsLocalRing.specializes_closedPoint y).map e.continuous
    exact ⟨U₀, V₀, hy.mem_open V₀.1.isOpen hx₀, e₀, h₀⟩
  refine ⟨n, ⟨fun g => ?_⟩⟩
  let z : ↑(pullback f f) := (delta f).base g
  let z' : ↑(pullback f f) := (sigmaHom G).base z
  have hz'1 : (pullback.fst f f).base z' = e.base (f.base g) := by
    change (delta f ≫ sigmaHom G ≫ pullback.fst f f).base g = (f ≫ e).base g
    rw [delta_sigmaHom_fst]
  have hz1 : (pullback.fst f f).base z = g := by
    change (delta f ≫ pullback.fst f f).base g = g
    rw [delta, pullback.lift_fst]
    rfl
  have h1 : HasChart n (pullback.snd f f) z' := HasChart.snd f (hz'1 ▸ hunit (f.base g))
  have h2 : HasChart n (pullback.snd f f) z := by
    have h1' : HasChart n ((sigma G).inv ≫ pullback.snd f f) z' := by rw [sigma_inv_snd]; exact h1
    have h3 := h1'.of_comp_isOpenImmersion (sigma G).inv (pullback.snd f f)
    have hzz : (sigma G).inv.base z' = z := by
      change ((sigma G).hom ≫ (sigma G).inv).base z = z
      rw [Iso.hom_inv_id]
      rfl
    rwa [hzz] at h3
  obtain ⟨m, hm⟩ := exists_hasChart f g
  have h4 : HasChart m (pullback.snd f f) z := HasChart.snd f (hz1.symm ▸ hm)
  have hmn : m = n := h4.unique h2
  subst hmn
  obtain ⟨U, V, hx, e', h⟩ := hm
  exact ⟨U.1, U.2, V.1, V.2, hx, e', h⟩

end P2mSmoothDim

end

end RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
theorem exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
      [Smooth f]
    (G : RelativeGroupLaw R f) :
    ∃ d : ℕ, SmoothOfRelativeDimension d f :=
  P2mSmoothDim.main G
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoNYLL04

section Src_DotTwoNeronPort173

section nonempty_pullback_exteriorPower_iso_exteriorPower_pullback

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback

universe u

open CategoryTheory

namespace AlgebraicGeometry
namespace Scheme
namespace Modules

variable {X : Scheme.{u}}

noncomputable def restrictPresheaf₀CompPresheafExteriorPowerIso (n : ℕ) (U : X.Opens) :
    presheafExteriorPower X n ⋙ restrictPresheaf₀ U ≅
      restrictPresheaf₀ U ⋙ presheafExteriorPower (U : Scheme.{u}) n :=
  NatIso.ofComponents
    (fun P => PresheafOfModules.isoMk (fun V => Iso.refl _) (fun V W f => by
      simp only [Iso.refl_hom]
      rfl))
    (fun φ => by
      ext V : 1
      simp only [Functor.comp_map, PresheafOfModules.comp_app]
      rfl)

noncomputable def restrictPresheafCompPresheafExteriorPowerIso (n : ℕ) (U : X.Opens) :
    presheafExteriorPower X n ⋙ restrictPresheaf U ≅
      restrictPresheaf U ⋙ presheafExteriorPower (U : Scheme.{u}) n :=
  Functor.isoWhiskerLeft _ (restrictPresheafIsoRestrictPresheaf₀ U) ≪≫
    restrictPresheaf₀CompPresheafExteriorPowerIso n U ≪≫
    Functor.isoWhiskerRight (restrictPresheafIsoRestrictPresheaf₀ U).symm _

section steps
variable (n : ℕ) (U : X.Opens) (M : X.Modules)

noncomputable def pullbackExteriorPowerIso_step1 :
    (Modules.pullback U.ι).obj ((exteriorPower X n).obj M) ≅
      (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((restrictPresheaf U).obj ((presheafExteriorPower X n).obj M.val)) :=
  (sheafificationCompPullbackIso U).app ((presheafExteriorPower X n).obj M.val)

noncomputable def pullbackExteriorPowerIso_step2 :
    (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((restrictPresheaf U).obj ((presheafExteriorPower X n).obj M.val)) ≅
      (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((presheafExteriorPower (U : Scheme.{u}) n).obj ((restrictPresheaf U).obj M.val)) :=
  (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).mapIso
    ((restrictPresheafCompPresheafExteriorPowerIso n U).app M.val)

noncomputable def pullbackExteriorPowerIso_step25 :
    (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((presheafExteriorPower (U : Scheme.{u}) n).obj ((restrictPresheaf U).obj M.val)) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((restrictOpen U).obj M) :=
  Iso.refl _

noncomputable def pullbackExteriorPowerIso_step3 :
    (exteriorPower (U : Scheme.{u}) n).obj ((restrictOpen U).obj M) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((Modules.pullback U.ι).obj M) :=
  (exteriorPower (U : Scheme.{u}) n).mapIso ((restrictOpenIsoPullback U).app M)

end steps

noncomputable def pullbackExteriorPowerIso (n : ℕ) (U : X.Opens) (M : X.Modules) :
    (Modules.pullback U.ι).obj ((exteriorPower X n).obj M) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((Modules.pullback U.ι).obj M) :=
  pullbackExteriorPowerIso_step1 n U M ≪≫ pullbackExteriorPowerIso_step2 n U M ≪≫
    pullbackExteriorPowerIso_step25 n U M ≪≫ pullbackExteriorPowerIso_step3 n U M

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation
end nonempty_pullback_exteriorPower_iso_exteriorPower_pullback
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback
universe u

open CategoryTheory

open AlgebraicGeometry AlgebraicGeometry in
theorem
  AlgebraicGeometry.Scheme.Modules.nonempty_pullback_exteriorPower_iso_exteriorPower_pullback
  {X : Scheme.{u}} (n : ℕ) (U : X.Opens) (M : X.Modules) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.exteriorPower X n).obj M) ≅
      (Scheme.Modules.exteriorPower (U : Scheme.{u}) n).obj ((Scheme.Modules.pullback U.ι).obj M))
          :=
  ⟨Scheme.Modules.pullbackExteriorPowerIso n U M⟩
end
section nonempty_exteriorPower_free_iso_unit

section ProofImplementation

open exteriorPower
open PresheafOfModules
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_nonempty_exteriorPower_free_iso_unit

universe u

open CategoryTheory
open CategoryTheory.Limits

namespace exteriorPower

variable (A : Type u) [CommRing A] (n : ℕ)

noncomputable scoped instance uniquePowersetCardFin : Unique (Set.powersetCard (Fin n) n) where
  default := Set.powersetCard.ofCard (n := n) (s := (Finset.univ : Finset (Fin n)))
    (by rw [Finset.card_univ, Fintype.card_fin])
  uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
    rw [Fintype.card_fin]; exact Set.powersetCard.card_eq s))

noncomputable def topForm : ⋀[A]^n (Fin n → A) :=
  ιMulti_family A n (Pi.basisFun A (Fin n)) default

noncomputable abbrev topBasis : Module.Basis (Set.powersetCard (Fin n) n) A (⋀[A]^n (Fin n → A)) :=
  (Pi.basisFun A (Fin n)).exteriorPower n

lemma topBasis_apply (s : Set.powersetCard (Fin n) n) : topBasis A n s = topForm A n := by
  rw [Subsingleton.elim s default, basis_apply]
  rfl

noncomputable def topEquiv : ⋀[A]^n (Fin n → A) ≃ₗ[A] A :=
  (topBasis A n).repr ≪≫ₗ Finsupp.uniqueLinearEquiv A A default

@[local simp] lemma topEquiv_topForm : topEquiv A n (topForm A n) = 1 := by
  have h := (topBasis A n).repr_self default
  rw [topBasis_apply] at h
  rw [topEquiv, LinearEquiv.trans_apply, h, Finsupp.uniqueLinearEquiv_apply,
    Finsupp.single_eq_same]

lemma topEquiv_symm_apply (a : A) : (topEquiv A n).symm a = a • topForm A n := by
  apply (topEquiv A n).injective
  rw [LinearEquiv.apply_symm_apply, map_smul (topEquiv A n) a (topForm A n), topEquiv_topForm,
    smul_eq_mul, mul_one]

lemma eq_topEquiv_smul_topForm (x : ⋀[A]^n (Fin n → A)) : x = topEquiv A n x • topForm A n := by
  conv_lhs => rw [← (topEquiv A n).symm_apply_apply x]
  rw [topEquiv_symm_apply]

lemma exists_eq_smul_topForm (x : ⋀[A]^n (Fin n → A)) : ∃ a : A, x = a • topForm A n :=
  ⟨_, eq_topEquiv_smul_topForm A n x⟩

end exteriorPower

namespace PresheafOfModules

variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ)

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.PresheafOfModules

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open scoped Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower in
lemma mapₗ_topForm {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ExteriorPower.mapₗ n (piPow R n) f (exteriorPower.topForm (R.obj X) n) =
      exteriorPower.topForm (R.obj Y) n := by
  have hmap := ExteriorPower.mapₗ_ιMulti n (piPow R n) f
    (fun i => (show (piPow R n).obj X from
      Pi.basisFun (R.obj X) (Fin n) ((Set.powersetCard.ofFinEmbEquiv.symm (default :
          Set.powersetCard (Fin n) n)) i)))
  exact hmap.trans (congrArg
    (fun v : Fin n → (piPow R n).obj Y =>
      exteriorPower.ιMulti (R.obj Y) n (M := (piPow R n).obj Y) v)
    (funext fun i => piPow_map_basisFun R n f _))

lemma topEquiv_mapₗ {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ⋀[R.obj X]^n (Fin n → R.obj X)) :
    exteriorPower.topEquiv (R.obj Y) n (ExteriorPower.mapₗ n (piPow R n) f x) =
      R.map f (exteriorPower.topEquiv (R.obj X) n x) := by
  obtain ⟨a, rfl⟩ := exteriorPower.exists_eq_smul_topForm (R.obj X) n x
  have hx : exteriorPower.topEquiv (R.obj X) n (a • exteriorPower.topForm (R.obj X) n) = a :=
    (congrArg (exteriorPower.topEquiv (R.obj X) n)
      (exteriorPower.topEquiv_symm_apply (R.obj X) n a).symm).trans
      ((exteriorPower.topEquiv (R.obj X) n).apply_symm_apply a)
  have hy : exteriorPower.topEquiv (R.obj Y) n
      (R.map f a • exteriorPower.topForm (R.obj Y) n) = R.map f a :=
    (congrArg (exteriorPower.topEquiv (R.obj Y) n)
      (exteriorPower.topEquiv_symm_apply (R.obj Y) n (R.map f a)).symm).trans
      ((exteriorPower.topEquiv (R.obj Y) n).apply_symm_apply (R.map f a))
  exact (congrArg (exteriorPower.topEquiv (R.obj Y) n)
    ((ExteriorPower.mapₗ_smul n (piPow R n) f a (exteriorPower.topForm (R.obj X) n)).trans
      (congrArg (fun z : ⋀[R.obj Y]^n (Fin n → R.obj Y) => R.map f a • z)
        (mapₗ_topForm R n f)))).trans (hy.trans (congrArg (fun a : R.obj X => R.map f a) hx).symm)

lemma unit_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : R.obj X) :
    ((unit (R ⋙ forget₂ CommRingCat RingCat)).map f
      (show (unit (R ⋙ forget₂ CommRingCat RingCat)).obj X from a) : R.obj Y) = R.map f a := rfl

noncomputable def piPowTopHomAb :
    ExteriorPower.presheafAb n (piPow R n) ⟶ (unit (R ⋙ forget₂ CommRingCat RingCat)).presheaf where
  app X := AddCommGrpCat.ofHom (X := ⋀[R.obj X]^n (Fin n → R.obj X)) (Y := R.obj X)
    (exteriorPower.topEquiv (R.obj X) n).toLinearMap.toAddMonoidHom
  naturality {X Y} f := by
    ext x
    exact topEquiv_mapₗ R n f x

noncomputable def piPowTopInvAb :
    (unit (R ⋙ forget₂ CommRingCat RingCat)).presheaf ⟶ ExteriorPower.presheafAb n (piPow R n) where
  app X := AddCommGrpCat.ofHom (X := R.obj X) (Y := ⋀[R.obj X]^n (Fin n → R.obj X))
    (LinearMap.toSpanSingleton (R.obj X) (⋀[R.obj X]^n (Fin n → R.obj X))
      (exteriorPower.topForm (R.obj X) n)).toAddMonoidHom
  naturality {X Y} f :=
    AddCommGrpCat.ext fun (a : R.obj X) =>
      ((ExteriorPower.mapₗ_smul n (piPow R n) f a
        (exteriorPower.topForm (R.obj X) n)).trans
          (congrArg (fun z : ⋀[R.obj Y]^n (Fin n → R.obj Y) => R.map f a • z)
            (mapₗ_topForm R n f))).symm

noncomputable def exteriorPowerPiPowIso :
    exteriorPower n (piPow R n) ≅ unit (R ⋙ forget₂ CommRingCat RingCat) where
  hom := homMk (piPowTopHomAb R n) (fun X r m =>
    map_smul (exteriorPower.topEquiv (R.obj X) n) (show R.obj X from r)
      (show ⋀[R.obj X]^n (Fin n → R.obj X) from m))
  inv := homMk (M₁ := unit _) (piPowTopInvAb R n) (fun X r a =>
    mul_smul (show R.obj X from r) (show R.obj X from a) (exteriorPower.topForm (R.obj X) n))
  hom_inv_id := by
    ext X : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (exteriorPower.eq_topEquiv_smul_topForm (R.obj X) n x).symm
  inv_hom_id := by
    ext X : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : R.obj X) => ?_)
    change exteriorPower.topEquiv (R.obj X) n (a • exteriorPower.topForm (R.obj X) n) = a
    rw [← exteriorPower.topEquiv_symm_apply, LinearEquiv.apply_symm_apply]

end PresheafOfModules

namespace AlgebraicGeometry
namespace Scheme
namespace Modules

open TopologicalSpace

variable (X : Scheme.{u}) (n : ℕ)

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules

noncomputable def sheafificationUnitIso :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (PresheafOfModules.unit _) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  (asIso (PresheafOfModules.sheafificationAdjunction
    (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit).app
    (SheafOfModules.unit X.ringCatSheaf)

noncomputable def exteriorPowerFreeIso :
    (exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  (exteriorPower X n).mapIso (freeIsoPiPow X n) ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (PresheafOfModules.exteriorPowerPiPowIso X.sheaf.obj n) ≪≫
    sheafificationUnitIso X

theorem nonempty_exteriorPowerFreeIso :
    Nonempty ((exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  ⟨exteriorPowerFreeIso X n⟩

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_nonempty_exteriorPower_free_iso_unit
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation
end nonempty_exteriorPower_free_iso_unit
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_nonempty_exteriorPower_free_iso_unit
universe u

open CategoryTheory
open CategoryTheory.Limits

open AlgebraicGeometry AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_free_iso_unit (X :
  Scheme.{u}) (n : ℕ) :
    Nonempty ((Scheme.Modules.exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPowerFreeIso X n
end
section isZero_exteriorPower_of_isLocallyFreeOfRank

section ProofImplementation

open exteriorPower
open PresheafOfModules
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isZero_exteriorPower_of_isLocallyFreeOfRank

universe u

open CategoryTheory
open CategoryTheory.Limits

namespace exteriorPower

lemma isEmpty_powersetCard_fin_of_lt {n m : ℕ} (h : n < m) : IsEmpty (Set.powersetCard (Fin n) m) :=
  ⟨fun s => by
    have h1 := Set.powersetCard.card_eq s
    have h2 : (s : Finset (Fin n)).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (s : Finset (Fin n))
    omega⟩

lemma subsingleton_pi_of_lt (A : Type u) [CommRing A] {n m : ℕ} (h : n < m) :
    Subsingleton (⋀[A]^m (Fin n → A)) := by
  have := isEmpty_powersetCard_fin_of_lt h
  exact ((Pi.basisFun A (Fin n)).exteriorPower m).repr.toEquiv.subsingleton

end exteriorPower

namespace PresheafOfModules

variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

lemma isZero_of_subsingleton {S : Cᵒᵖ ⥤ RingCat.{u}} (P : PresheafOfModules.{u} S)
    (h : ∀ X : Cᵒᵖ, Subsingleton (P.obj X)) : IsZero P := by
  rw [IsZero.iff_id_eq_zero]
  ext X : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (h X).elim _ _

lemma isZero_exteriorPower_piPow {n m : ℕ} (h : n < m) :
    IsZero ((exteriorPowerFunctor R m).obj ((open AlgebraicCurves.Geometry.Sheaves.Proofs in
        Scheme_Modules_IsLocallyFreeOfRank_exists_basis.PresheafOfModules.piPow R n))) :=
  isZero_of_subsingleton _ (fun X => exteriorPower.subsingleton_pi_of_lt (R.obj X) h)

end PresheafOfModules

namespace AlgebraicGeometry
namespace Scheme
namespace Modules

open TopologicalSpace

variable (X : Scheme.{u})

lemma isZero_exteriorPower_free_of_lt {n m : ℕ} (h : n < m) :
    IsZero ((exteriorPower X m).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n)))) := by
  refine IsZero.of_iso ?_ ((exteriorPower X m).mapIso
    (open AlgebraicCurves.Geometry.Sheaves.Proofs in
      open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules in
        freeIsoPiPow X n))
  change IsZero ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    ((PresheafOfModules.exteriorPowerFunctor X.sheaf.obj m).obj ((open
      AlgebraicCurves.Geometry.Sheaves.Proofs in
        Scheme_Modules_IsLocallyFreeOfRank_exists_basis.PresheafOfModules.piPow X.sheaf.obj
          n))))
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map_isZero
    (PresheafOfModules.isZero_exteriorPower_piPow X.sheaf.obj h)

variable {X}

theorem isZero_exteriorPower_of_isLocallyFreeOfRank {n m : ℕ} {M : X.Modules}
    (hM : IsLocallyFreeOfRank n M) (h : n < m) : IsZero ((exteriorPower X m).obj M) := by
  refine isZero_of_forall_exists_isZero_pullback_obj _ (fun x => ?_)
  obtain ⟨U, hxU, ⟨e⟩⟩ := hM.exists_trivialization x
  obtain ⟨e₁⟩ := nonempty_pullback_exteriorPower_iso_exteriorPower_pullback m U M
  exact ⟨U, hxU, (isZero_exteriorPower_free_of_lt (U : Scheme.{u}) h).of_iso
    (e₁ ≪≫ (exteriorPower (U : Scheme.{u}) m).mapIso e)⟩

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_isZero_exteriorPower_of_isLocallyFreeOfRank
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation
end isZero_exteriorPower_of_isLocallyFreeOfRank
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_exteriorPower_of_isLocallyFreeOfRank
universe u

open CategoryTheory
open CategoryTheory.Limits

open AlgebraicGeometry in
open Scheme_Modules_isZero_exteriorPower_of_isLocallyFreeOfRank.AlgebraicGeometry.Scheme in
theorem AlgebraicGeometry.Scheme.Modules.isZero_exteriorPower_of_isLocallyFreeOfRank
    {X : Scheme.{u}} {n m : ℕ} {M : X.Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank n M) (h : n < m) :
    Limits.IsZero ((Scheme.Modules.exteriorPower X m).obj M) :=
  AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isZero_exteriorPower_of_isLocallyFreeOfRank.AlgebraicGeometry.Scheme.Modules.isZero_exteriorPower_of_isLocallyFreeOfRank hM h
end

end Src_DotTwoNeronPort173

section Src_DotTwoTamePort050

namespace ValuationTheory

noncomputable section

universe u v w

namespace DiscreteValuationField

namespace Valuation

variable {K : Type u} [Field K]
variable {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]

class IsCompleteDiscrete (val : Valuation K Gamma) : Prop where

  [isRankOneDiscrete : val.IsRankOneDiscrete]

  isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring

instance IsCompleteDiscrete.isRankOneDiscrete_inst (val : Valuation K Gamma)
    [h : IsCompleteDiscrete val] : val.IsRankOneDiscrete := h.isRankOneDiscrete

theorem isAdicComplete (val : Valuation K Gamma) [IsCompleteDiscrete val] :
    IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring :=
  IsCompleteDiscrete.isAdicComplete (val := val)

instance isCompleteDiscrete_comap_ringEquiv
    {L : Type w} [Field L]
    (val : Valuation K Gamma) [IsCompleteDiscrete val] (e : L ≃+* K) :
    IsCompleteDiscrete (val.comap (e : L →+* K)) where
  isRankOneDiscrete := isRankOneDiscrete_comap_ringEquiv val e
  isAdicComplete := by
    let r := valuationSubringRingEquivOfComap val e
    have hmap :
        (IsLocalRing.maximalIdeal val.valuationSubring).map
            (r.symm : val.valuationSubring →+*
              (val.comap (e : L →+* K)).valuationSubring) =
          IsLocalRing.maximalIdeal
            (val.comap (e : L →+* K)).valuationSubring := by
      calc
        (IsLocalRing.maximalIdeal val.valuationSubring).map
            (r.symm : val.valuationSubring →+*
              (val.comap (e : L →+* K)).valuationSubring) =
            (IsLocalRing.maximalIdeal val.valuationSubring).comap
              (r : (val.comap (e : L →+* K)).valuationSubring →+*
                val.valuationSubring) := Ideal.map_symm r
        _ = IsLocalRing.maximalIdeal
              (val.comap (e : L →+* K)).valuationSubring :=
          maximalIdeal_comap_valuationSubringRingEquivOfComap val e
    let : IsAdicComplete
        (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring :=
      isAdicComplete val
    simpa [hmap] using
      (isAdicComplete_map_ringEquiv
        (I := IsLocalRing.maximalIdeal val.valuationSubring) r.symm)

theorem henselianRing (val : Valuation K Gamma) [IsCompleteDiscrete val] :
    HenselianRing val.valuationSubring (IsLocalRing.maximalIdeal val.valuationSubring) := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring)
      val.valuationSubring := isAdicComplete val
  infer_instance

theorem mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
    (val : Valuation K Gamma) [val.IsRankOneDiscrete]
    {pi x : val.valuationSubring}
    (hpi : val.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal val.valuationSubring ^ n ↔
      val (x : K) ≤ val ((pi ^ n : val.valuationSubring) : K) := by
  rw [hpi.is_generator, Ideal.span_singleton_pow]
  simpa [Ideal.mem_span_singleton] using
    (Valuation.Integers.dvd_iff_le
      (Valuation.valuationSubring.integers (v := val))
      (x := pi ^ n) (y := x))

end Valuation

structure CompleteDVF (K : Type u) [Field K] where

  ValueGroup : Type v

  [instValueGroup : LinearOrderedCommGroupWithZero ValueGroup]

  valuation : Valuation K ValueGroup

  [instCompleteDiscrete : Valuation.IsCompleteDiscrete valuation]

instance CompleteDVF.instValueGroup_inst {K : Type u} [Field K] (D : CompleteDVF.{u, v} K) :
    LinearOrderedCommGroupWithZero D.ValueGroup := D.instValueGroup

instance CompleteDVF.instCompleteDiscrete_inst {K : Type u} [Field K] (D : CompleteDVF.{u, v} K) :
    Valuation.IsCompleteDiscrete D.valuation := D.instCompleteDiscrete

namespace CompleteDVF

variable {K : Type u} [Field K]

abbrev toHenselianDVF (F : CompleteDVF.{u, v} K) : HenselianDVF.{u, v} K where
  toDVF :=
    { ValueGroup := F.ValueGroup
      valuation := F.valuation }
  instHenselian := by
    change HenselianRing F.valuation.valuationSubring
      (IsLocalRing.maximalIdeal F.valuation.valuationSubring)
    exact Valuation.henselianRing F.valuation

abbrev toDVF (F : CompleteDVF.{u, v} K) : DVF.{u, v} K :=
  F.toHenselianDVF.toDVF

abbrev valuationSubring (F : CompleteDVF.{u, v} K) : Type u :=
  F.toHenselianDVF.valuationSubring

abbrev maximalIdeal (F : CompleteDVF.{u, v} K) : Ideal F.valuationSubring :=
  F.toHenselianDVF.maximalIdeal

abbrev residueField (F : CompleteDVF.{u, v} K) : Type u :=
  F.toHenselianDVF.residueField

abbrev residueMap (F : CompleteDVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toHenselianDVF.residueMap

theorem valuationSubring_isDiscreteValuationRing (F : CompleteDVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  F.toDVF.valuationSubring_isDiscreteValuationRing

theorem isAdicComplete (F : CompleteDVF.{u, v} K) :
    IsAdicComplete F.maximalIdeal F.valuationSubring := by
  change IsAdicComplete
    (IsLocalRing.maximalIdeal F.valuation.valuationSubring)
    F.valuation.valuationSubring
  exact Valuation.isAdicComplete F.valuation

instance instIsAdicComplete (F : CompleteDVF.{u, v} K) :
    IsAdicComplete F.maximalIdeal F.valuationSubring :=
  F.isAdicComplete

theorem henselianRing (F : CompleteDVF.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal :=
  F.toHenselianDVF.henselianRing

theorem mem_valuationSubring_iff (F : CompleteDVF.{u, v} K) (x : K) :
    x ∈ F.valuation.valuationSubring ↔ F.valuation x <= 1 :=
  F.toDVF.mem_valuationSubring_iff x

theorem mem_maximalIdeal_iff (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    x ∈ F.maximalIdeal ↔ F.valuation (x : K) < 1 :=
  F.toDVF.mem_maximalIdeal_iff x

theorem residue_eq_zero_iff (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x = 0 ↔ x ∈ F.maximalIdeal :=
  IsLocalRing.residue_eq_zero_iff x

theorem residue_ne_zero_iff_isUnit (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x ≠ 0 ↔ IsUnit x :=
  IsLocalRing.residue_ne_zero_iff_isUnit x

theorem residue_surjective (F : CompleteDVF.{u, v} K) :
    Function.Surjective F.residueMap :=
  IsLocalRing.residue_surjective

theorem exists_uniformizer (F : CompleteDVF.{u, v} K) :
    Exists (fun pi : F.valuationSubring => F.valuation.IsUniformizer (pi : K)) :=
  F.toDVF.exists_uniformizer

theorem uniformizer_mem_maximalIdeal (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∈ F.maximalIdeal :=
  F.toDVF.uniformizer_mem_maximalIdeal hpi

theorem maximalIdeal_eq_span_uniformizer (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    F.maximalIdeal = Ideal.span ({pi} : Set F.valuationSubring) :=
  F.toDVF.maximalIdeal_eq_span_uniformizer hpi

theorem maximalIdeal_pow_eq_span_uniformizer_pow (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    F.maximalIdeal ^ n = Ideal.span ({pi ^ n} : Set F.valuationSubring) :=
  F.toDVF.maximalIdeal_pow_eq_span_uniformizer_pow hpi n

theorem mem_maximalIdeal_pow_iff_uniformizer_pow_dvd (F : CompleteDVF.{u, v} K)
    {pi x : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ F.maximalIdeal ^ n ↔ pi ^ n ∣ x :=
  F.toDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hpi n

theorem uniformizer_not_mem_maximalIdeal_sq (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∉ F.maximalIdeal ^ 2 :=
  F.toDVF.uniformizer_not_mem_maximalIdeal_sq hpi

theorem nonzero_ideal_eq_maximalIdeal_pow (F : CompleteDVF.{u, v} K)
    (I : Ideal F.valuationSubring) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = F.maximalIdeal ^ n :=
  F.toDVF.nonzero_ideal_eq_maximalIdeal_pow I hI

theorem principalAdicComplete_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsAdicComplete (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring := by
  have hspan_ne :
      Ideal.span ({π} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hπ_bot : π ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self π
    exact hπ_ne (by simpa using hπ_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({π} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hn⟩
  have hspan_le :
      Ideal.span ({π} : Set F.valuationSubring) ≤ F.maximalIdeal := by
    rw [Ideal.span_le]
    intro x hx
    have hxπ : x = π := by simpa using hx
    simpa [hxπ] using hπ_mem
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    have htop_le : (⊤ : Ideal F.valuationSubring) ≤ F.maximalIdeal := by
      simpa [hn, hn_zero] using hspan_le
    have hone : (1 : F.valuationSubring) ∈ F.maximalIdeal :=
      htop_le trivial
    exact
      (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime.one_notMem
        hone
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne_zero
  have hmax_complete : IsAdicComplete F.maximalIdeal F.valuationSubring :=
    F.isAdicComplete
  let : IsAdicComplete F.maximalIdeal F.valuationSubring := hmax_complete
  have hpow :
      IsAdicComplete (F.maximalIdeal ^ n) F.valuationSubring :=
    isAdicComplete_pow_of_isAdicComplete
      (M := F.valuationSubring) F.maximalIdeal hn_pos
  simpa [hn] using hpow

theorem principalPrecomplete_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsPrecomplete (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring :=
  (F.principalAdicComplete_of_ne_zero_mem_maximalIdeal
    hπ_ne hπ_mem).toIsPrecomplete

theorem principalHausdorff_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsHausdorff (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring :=
  (F.principalAdicComplete_of_ne_zero_mem_maximalIdeal
    hπ_ne hπ_mem).toIsHausdorff

theorem maximalIdeal_ne_bot (F : CompleteDVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ := by
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  intro hbot
  have hmem : pi ∈ (⊥ : Ideal F.valuationSubring) := by
    rw [← hbot]
    exact F.uniformizer_mem_maximalIdeal hpi
  have hzero_sub : pi = 0 := by
    simpa using hmem
  apply hpi.ne_zero
  exact Subtype.ext_iff.mp hzero_sub

theorem uniformizer_pow_not_mem_maximalIdeal_pow_succ
    (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    pi ^ n ∉ F.maximalIdeal ^ (n + 1) :=
  F.toDVF.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi n

theorem eq_zero_of_mem_maximalIdeal_pow_all
    (F : CompleteDVF.{u, v} K) {x : F.valuationSubring}
    (hx : ∀ n : ℕ, x ∈ F.maximalIdeal ^ n) :
    x = 0 := by
  by_contra hx_ne
  have hspan_ne : Ideal.span ({x} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hx_bot : x ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self x
    exact hx_ne (by simpa using hx_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({x} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hspan_eq⟩
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  have hspan_le : Ideal.span ({x} : Set F.valuationSubring) ≤
      F.maximalIdeal ^ (n + 1) := by
    rw [Ideal.span_le]
    intro y hy
    have hyx : y = x := by simpa using hy
    simpa [hyx] using hx (n + 1)
  have hle : F.maximalIdeal ^ n ≤ F.maximalIdeal ^ (n + 1) := by
    simpa [hspan_eq] using hspan_le
  have hpow_mem : pi ^ n ∈ F.maximalIdeal ^ n := by
    rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n]
    exact Ideal.mem_span_singleton_self (pi ^ n)
  exact F.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi n (hle hpow_mem)

theorem unit_eq_of_idealQuotient_eq_all
    (F : CompleteDVF.{u, v} K) {u₁ u₂ : F.valuationSubringˣ}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₁ : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₂ : F.valuationSubring)) :
    u₁ = u₂ := by
  apply Units.ext
  have hsub :
      ∀ n : ℕ,
        (u₁ : F.valuationSubring) - (u₂ : F.valuationSubring) ∈
          F.maximalIdeal ^ n := by
    intro n
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n)
        (x := (u₁ : F.valuationSubring))
        (y := (u₂ : F.valuationSubring))).1 (h n)
  exact sub_eq_zero.mp (F.eq_zero_of_mem_maximalIdeal_pow_all hsub)

end CompleteDVF
end DiscreteValuationField

end

end ValuationTheory

namespace LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation

universe u

def completeDVFOfWithZeroValuation
    {K : Type u} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v] :
    ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K where
  ValueGroup := WithZero (Multiplicative ℤ)
  valuation := v
  instCompleteDiscrete := inferInstance

end LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation

end Src_DotTwoTamePort050

section Src_DotTwoTateBasis

universe u

section

namespace TateModule.BasisProofs

open Submodule TateModule

variable {p : ℕ} {M : Type u} [AddCommGroup M] {r : ℕ}

private theorem finite_torsionBy' [Fact p.Prime]
    (hcard : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) (n : ℕ) :
    Finite (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :=
  Nat.finite_of_card_ne_zero (by
    rw [hcard n]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

private theorem mulP_surjective' [Fact p.Prime]
    (hcard : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) (n : ℕ) :
    Function.Surjective (mulP p M n) := by
  have : Finite (torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)) :=
    finite_torsionBy' hcard (n + 1)
  have : Finite (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) := finite_torsionBy' hcard n
  have hker : Nat.card (mulP p M n).ker = p ^ r := by
    rw [Nat.card_congr (kerMulPEquiv p M n), hcard 1, pow_one]
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulP p M n).ker
  rw [hcard (n + 1), Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (mulP p M n)).toEquiv,
    hker] at h
  have hrange : Nat.card (mulP p M n).range = Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) := by
    rw [hcard n]
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos r) ?_
    rw [← h, pow_succ, mul_pow]
  rw [← AddMonoidHom.range_eq_top]
  exact AddSubgroup.eq_top_of_card_eq _ hrange

private theorem proj_surjective' [Fact p.Prime]
    (hcard : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) (n : ℕ) :
    ∀ m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ), ∃ x : TateModule p M, proj p M n x = m := by
  intro m hm
  choose next hnext using fun k (m : torsionBy ℤ M ((p ^ k : ℕ) : ℤ)) => mulP_surjective' hcard k m
  refine ⟨⟨liftFun next n ⟨m, hm⟩,
    liftFun_mem (fun k m => congrArg Subtype.val (hnext k m)) n ⟨m, hm⟩⟩, ?_⟩
  rw [proj_apply]
  change liftFun next n ⟨m, hm⟩ n = m
  rw [liftFun_of_le le_rfl, coe_liftAux_congr (Nat.sub_self n)]
  rfl

private theorem exists_tuple_of_card_eq_pow [Fact p.Prime] {V : Type u} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] (hV : Nat.card V = p ^ r) :
    ∃ v : Fin r → V, ∀ a : Fin r → ℤ, ∑ i, a i • v i = 0 → ∀ i, (p : ℤ) ∣ a i := by
  have hp : p.Prime := Fact.out
  have hrank : Module.finrank (ZMod p) V = r := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [hV, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) V hrank
  refine ⟨b, fun a h => ?_⟩
  have h' : ∑ i, ((a i : ZMod p)) • b i = 0 := by
    simp only [Int.cast_smul_eq_zsmul]; exact h
  have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => (a i : ZMod p)) h'
  exact fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp (hli i)

private theorem exists_indep_tuple_torsionBy_one [Fact p.Prime]
    (hcard : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    ∃ e : Fin r → M, (∀ i, e i ∈ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) ∧
      ∀ a : Fin r → ℤ, ∑ i, a i • e i = 0 → ∀ i, (p : ℤ) ∣ a i := by
  have : Finite (torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) := finite_torsionBy' hcard 1
  have hmod : ∀ m : torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ), p • m = 0 := fun m =>
    Subtype.ext (by
      rw [coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℤ, Submodule.coe_zero]
      exact smul_eq_zero_of_mem_torsionBy_one m.2)
  let : Module (ZMod p) (torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) := AddCommGroup.zmodModule hmod
  have h1 : Nat.card (torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) = p ^ r := by rw [hcard 1, pow_one]
  obtain ⟨v, hv⟩ := exists_tuple_of_card_eq_pow (p := p) h1
  refine ⟨fun i => (v i : M), fun i => (v i).2, fun a ha => hv a (Subtype.ext ?_)⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [coe_smul_of_tower, Submodule.coe_zero]
  exact ha

private theorem exists_tuple' [Fact p.Prime]
    (hcard : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    ∃ x : Fin r → TateModule p M,
      ∀ a : Fin r → ℤ, ∑ i, a i • ((x i : ℕ → M)) 1 = 0 → ∀ i, (p : ℤ) ∣ a i := by
  obtain ⟨e, he, h1⟩ := exists_indep_tuple_torsionBy_one hcard
  choose x hx using fun i => proj_surjective' hcard 1 (e i) (he i)
  have hx1 : ∀ i : Fin r, ((x i : ℕ → M)) 1 = e i := fun i => by
    have h := hx i; rwa [proj_apply] at h
  refine ⟨x, fun a ha => h1 a ?_⟩
  calc ∑ i, a i • e i
      = ∑ i, a i • ((x i : ℕ → M)) 1 := Finset.sum_congr rfl fun i _ => by rw [hx1 i]
    _ = 0 := ha

variable [Fact p.Prime]

omit [Fact p.Prime] in
private theorem dvd_of_rel_apply {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 →
      ∀ i, (p : ℤ) ∣ a i) :
    ∀ (n : ℕ) (a : Fin r → ℤ), (∑ i, a i • ((x i : TateModule p M) : ℕ → M) n) = 0 →
      ∀ i, ((p ^ n : ℕ) : ℤ) ∣ a i := by
  intro n
  induction n with
  | zero =>
    intro a _ i
    rw [pow_zero, Nat.cast_one]
    exact one_dvd (a i)
  | succ n ih =>
    intro a hab
    have hab1 : (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 := by
      have hcp : ∀ i, ((p ^ n : ℕ) : ℤ) • ((x i : TateModule p M) : ℕ → M) (n + 1) =
          ((x i : TateModule p M) : ℕ → M) 1 := fun i => Nat.add_comm n 1 ▸ compat_pow (x i) 1 n
      calc ∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1
          = ((p ^ n : ℕ) : ℤ) • ∑ i, a i • ((x i : TateModule p M) : ℕ → M) (n + 1) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, hcp]
        _ = 0 := by rw [hab, smul_zero]
    choose a' ha' using fun i => h1 a hab1 i
    have hab' : (∑ i, a' i • ((x i : TateModule p M) : ℕ → M) n) = 0 := by
      refine hab.symm.trans (Finset.sum_congr rfl fun i _ => ?_) |>.symm
      rw [ha', mul_comm, mul_smul, compat]
    intro i
    rw [pow_succ', Nat.cast_mul, ha']
    exact mul_dvd_mul_left _ (ih a' hab' i)

private noncomputable def levelMap (x : Fin r → TateModule p M) (n : ℕ)
    (c : Fin r → ZMod (p ^ n)) : torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  ⟨∑ i, ((c i).val : ℤ) • ((x i : TateModule p M) : ℕ → M) n, by
    rw [mem_torsionBy_iff, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, TateModule.torsion, smul_zero]⟩

private theorem levelMap_injective {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 → ∀ i, (p : ℤ) ∣ a i)
    (n : ℕ) : Function.Injective (levelMap x n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro c d h
  have h' : (∑ i, (((c i).val : ℤ) - (d i).val) • ((x i : TateModule p M) : ℕ → M) n) = 0 := by
    have hv := sub_eq_zero.mpr (congrArg Subtype.val h)
    simp only [levelMap, ← Finset.sum_sub_distrib, ← sub_smul] at hv
    exact hv
  have key : ∀ {u v : ZMod (p ^ n)}, ((p ^ n : ℕ) : ℤ) ∣ (u.val : ℤ) - v.val → u = v :=
      fun {u v} huv => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (v.val : ℤ) (u.val : ℤ) (p ^ n)).mpr huv
    rwa [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, eq_comm] at this
  exact funext fun i => key (dvd_of_rel_apply h1 n _ h' i)

private theorem levelMap_bijective
    (hcard' : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 → ∀ i, (p : ℤ) ∣ a i)
    (n : ℕ) : Function.Bijective (levelMap x n) := by
  have : Finite (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) := finite_torsionBy' hcard' n
  refine (levelMap_injective h1 n).bijective_of_nat_card_le ?_
  rw [hcard', Nat.card_pi, Finset.prod_const, Nat.card_zmod, Finset.card_univ, Fintype.card_fin]

private theorem exists_eq_levelMap
    (hcard' : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 → ∀ i, (p : ℤ) ∣ a i)
    (n : ℕ) {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    ∃ a : Fin r → ℕ, (∑ i, (a i : ℤ) • ((x i : TateModule p M) : ℕ → M) n) = m := by
  obtain ⟨c, hc⟩ := (levelMap_bijective hcard' h1 n).2 ⟨m, hm⟩
  exact ⟨fun i => (c i).val, congrArg Subtype.val hc⟩

omit [Fact p.Prime] in
private theorem coe_sum_apply (f : Fin r → TateModule p M) (n : ℕ) :
    ((∑ i, f i : TateModule p M) : ℕ → M) n = ∑ i, ((f i : TateModule p M) : ℕ → M) n := by
  rw [AddSubgroup.val_finsetSum]; exact Finset.sum_apply n Finset.univ _

private theorem linearIndependent_tuple {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 →
      ∀ i, (p : ℤ) ∣ a i) :
    LinearIndependent ℤ_[p] x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlev : ∀ n i, ((p ^ n : ℕ) : ℤ) ∣ ((g i).appr n : ℤ) := fun n =>
    dvd_of_rel_apply h1 n (fun i => ((g i).appr n : ℤ)) (by
      have hn : ((∑ i, g i • x i : TateModule p M) : ℕ → M) n = 0 := by
        rw [hg, TateModule.coe_zero, Pi.zero_apply]
      rw [coe_sum_apply] at hn
      simp only [TateModule.smul_apply] at hn
      exact hn)
  intro i
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_zero, toZModPow_eq_appr, ZMod.natCast_eq_zero_iff]
  exact Int.natCast_dvd_natCast.mp (hlev n i)

private theorem mem_span_tuple
    (hcard' : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 → ∀ i, (p : ℤ) ∣ a i)
    (z : TateModule p M) : ∃ s : Fin r → ℤ_[p], (∑ i, s i • x i) = z := by
  choose a ha using fun n => exists_eq_levelMap hcard' h1 n (proj_mem_torsionBy n z)
  have hcompat : ∀ n i, ((p ^ n : ℕ) : ℤ) ∣ (a (n + 1) i : ℤ) - a n i := fun n =>
    dvd_of_rel_apply h1 n (fun i => (a (n + 1) i : ℤ) - a n i) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ha n, sub_eq_zero, proj_apply,
        ← compat z n, ← proj_apply (n + 1) z, ← ha (n + 1), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, compat])
  have hci : ∀ (i : Fin r) (k : ℕ),
      (p : ℤ) ^ k ∣ (fun k => (a k i : ℤ)) (k + 1) - (fun k => (a k i : ℤ)) k :=
    fun i k => by rw [← Nat.cast_pow]; exact hcompat k i
  refine ⟨fun i => PadicInt.ofIntSeq (fun k => (a k i : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (hci i)),
    Subtype.ext (funext fun n => ?_)⟩
  rw [← proj_apply n z, ← ha n]
  rw [coe_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TateModule.smul_apply]
  refine natCast_smul_eq_of_zmod_eq (TateModule.torsion (x i) n) ?_
  rw [← toZModPow_eq_appr,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun k => (a k i : ℤ)) p (hci i) n, Int.cast_natCast]

private theorem top_le_span_tuple
    (hcard' : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {x : Fin r → TateModule p M}
    (h1 : ∀ a : Fin r → ℤ, (∑ i, a i • ((x i : TateModule p M) : ℕ → M) 1) = 0 →
      ∀ i, (p : ℤ) ∣ a i) :
    ⊤ ≤ span ℤ_[p] (Set.range x) := by
  rw [top_le_span_range_iff_forall_exists_fun]
  exact mem_span_tuple hcard' h1

private noncomputable def basisOfCardPow
    (hcard' : ∀ n : ℕ, Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    Module.Basis (Fin r) ℤ_[p] (TateModule p M) :=
  Module.Basis.mk (v := (exists_tuple' hcard').choose)
    (linearIndependent_tuple (exists_tuple' hcard').choose_spec)
    (top_le_span_tuple hcard' (exists_tuple' hcard').choose_spec)

end TateModule.BasisProofs

theorem TateModule.nonempty_basis_of_card_torsionBy
    (p : ℕ) [Fact p.Prime] {M : Type u} [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    Nonempty (Module.Basis (Fin r) ℤ_[p] (TateModule p M)) :=
  ⟨TateModule.BasisProofs.basisOfCardPow hcard⟩

end

section

theorem TateModule.exists_proj_eq_of_mem_torsionBy
    (p : ℕ) [Fact p.Prime] {M : Type u} [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (n : ℕ) (m : M) (hm : m ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    ∃ x : TateModule p M, TateModule.proj p M n x = m :=
  TateModule.BasisProofs.proj_surjective' hcard n m hm

theorem TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
    (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    Nonempty (Module.Basis (Fin r) ℤ_[p] (TateModule p M)) ∧
    ∀ (n : ℕ) (m : M), ((p ^ n : ℕ) : ℤ) • m = 0 →
      ∃ x : TateModule p M, (x : ℕ → M) n = m := by
  refine ⟨TateModule.nonempty_basis_of_card_torsionBy p r hcard, fun n m hm => ?_⟩
  obtain ⟨x, hx⟩ := TateModule.exists_proj_eq_of_mem_torsionBy p r hcard n m
    ((Submodule.mem_torsionBy_iff _ _).2 hm)
  exact ⟨x, hx⟩

end

end Src_DotTwoTateBasis

section Src_DotTwoTorusNYLL08

universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

theorem overPullback_map_isPullback {S S' : Scheme.{u}} (s : S' ⟶ S)
    {X Y : Over S} (m : X ⟶ Y) :
    IsPullback ((Over.pullback s).map m).left (pullback.fst X.hom s)
      (pullback.fst Y.hom s) m.left := by
  have h₁ : ((Over.pullback s).map m).left ≫ pullback.snd Y.hom s =
      pullback.snd X.hom s := pullback.lift_snd _ _ _
  have h₂ : ((Over.pullback s).map m).left ≫ pullback.fst Y.hom s =
      pullback.fst X.hom s ≫ m.left := pullback.lift_fst _ _ _
  apply IsPullback.of_right (h₁₁ := ((Over.pullback s).map m).left)
    (h₁₂ := pullback.snd Y.hom s) ?_ h₂ (IsPullback.of_hasPullback Y.hom s).flip
  rw [h₁, Over.w m]
  exact (IsPullback.of_hasPullback X.hom s).flip

theorem property_of_overPullback_map {S S' : Scheme.{u}} (s : S' ⟶ S)
    [Flat s] [Surjective s] [QuasiCompact s]
    {X Y : Over S} (m : X ⟶ Y) (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hm : P ((Over.pullback s).map m).left) : P m.left :=
  MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (overPullback_map_isPullback s m)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hm

theorem existsUnique_overPullback_map_of_kernelPair {S S' : Scheme.{u}} (s : S' ⟶ S)
    [Flat s] [Surjective s] [QuasiCompact s]
    {X Y : Over S} (m' : (Over.pullback s).obj X ⟶ (Over.pullback s).obj Y)
    (hcompat :
      pullback.fst (pullback.fst X.hom s) (pullback.fst X.hom s) ≫
          m'.left ≫ pullback.fst Y.hom s =
        pullback.snd (pullback.fst X.hom s) (pullback.fst X.hom s) ≫
          m'.left ≫ pullback.fst Y.hom s) :
    ∃! m : X ⟶ Y, (Over.pullback s).map m = m' := by
  let pX := pullback.fst X.hom s
  let pY := pullback.fst Y.hom s
  let d := m'.left ≫ pY
  have hrel : ∀ {Z : Scheme.{u}} (a b : Z ⟶ pullback X.hom s),
      a ≫ pX = b ≫ pX → a ≫ d = b ≫ d := by
    intro Z a b hab
    let z := pullback.lift a b hab
    have hc : pullback.fst pX pX ≫ d = pullback.snd pX pX ≫ d := hcompat
    have hfst : z ≫ pullback.fst pX pX = a := pullback.lift_fst _ _ _
    have hsnd : z ≫ pullback.snd pX pX = b := pullback.lift_snd _ _ _
    simpa only [← Category.assoc, hfst, hsnd] using congrArg (fun t => z ≫ t) hc
  let f : X.left ⟶ Y.left := EffectiveEpi.desc pX d hrel
  have hf : pX ≫ f = d := EffectiveEpi.fac pX d hrel
  have hw : f ≫ Y.hom = X.hom := by
    apply (cancel_epi pX).mp
    calc
      pX ≫ (f ≫ Y.hom) = (pX ≫ f) ≫ Y.hom := (Category.assoc _ _ _).symm
      _ = (m'.left ≫ pY) ≫ Y.hom := congrArg (fun t => t ≫ Y.hom) hf
      _ = pX ≫ X.hom := by
        change (m'.left ≫ pullback.fst Y.hom s) ≫ Y.hom =
          pullback.fst X.hom s ≫ X.hom
        have hm' : m'.left ≫ pullback.snd Y.hom s = pullback.snd X.hom s :=
          Over.w m'
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          hm', ← pullback.condition]
  let m : X ⟶ Y := Over.homMk f hw
  have hm : (Over.pullback s).map m = m' := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hf
    · exact (pullback.lift_snd _ _ _).trans (Over.w m').symm
  refine ⟨m, hm, ?_⟩
  intro n hn
  apply Over.OverMorphism.ext
  apply (cancel_epi pX).mp
  have h := congrArg (fun t => t.left ≫ pY) hn
  have hfst : ((Over.pullback s).map n).left ≫ pY = pX ≫ n.left :=
    pullback.lift_fst _ _ _
  exact hfst.symm.trans (h.trans hf.symm)

theorem existsUnique_overPullback_map_of_geometricPoints
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra.IsSeparable K L] {X Y : Over (Spec (CommRingCat.of K))}
    [Smooth X.hom] [IsSeparated Y.hom]
    (m : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj Y)
    (hvalue : ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (x₁ x₂ : Spec (CommRingCat.of Ω) ⟶
        pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
      (x₁ ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ≫ X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap K Ω)) →
      x₁ ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          x₂ ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) →
      x₁ ≫ m.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        x₂ ≫ m.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    ∃! f : X ⟶ Y,
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map f = m := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let p := pullback.fst X.hom s
  let pY := pullback.fst Y.hom s
  have : Algebra.Etale K L :=
    ⟨Algebra.FormallyEtale.of_isSeparable K L,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Etale s := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have : Surjective s :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr
        (inferInstanceAs (Module.FaithfullyFlat K L)))).2
  let w : pullback p p ⟶ Spec (CommRingCat.of K) := pullback.fst p p ≫ p ≫ X.hom
  have : Smooth w := inferInstance
  have : IsReduced (Over.mk w).left := isReduced_of_smooth_of_field w
  have hm : m.left ≫ pY ≫ Y.hom = p ≫ X.hom := by
    change m.left ≫ pullback.fst Y.hom s ≫ Y.hom = pullback.fst X.hom s ≫ X.hom
    have hm' : m.left ≫ pullback.snd Y.hom s = pullback.snd X.hom s := Over.w m
    rw [pullback.condition, ← Category.assoc, hm', ← pullback.condition]
  let f₁ : Over.mk w ⟶ Y :=
    Over.homMk (pullback.fst p p ≫ m.left ≫ pY) (by
      change (pullback.fst p p ≫ m.left ≫ pY) ≫ Y.hom = w
      simpa only [w, Category.assoc] using congrArg (fun t => pullback.fst p p ≫ t) hm)
  let f₂ : Over.mk w ⟶ Y :=
    Over.homMk (pullback.snd p p ≫ m.left ≫ pY) (by
      calc
        _ = (pullback.snd p p ≫ p) ≫ X.hom := by simp only [Category.assoc, hm]
        _ = (pullback.fst p p ≫ p) ≫ X.hom :=
          congrArg (fun t => t ≫ X.hom) (pullback.condition (f := p) (g := p)).symm
        _ = w := Category.assoc _ _ _)
  have heq : f₁ = f₂ := by
    apply GroupSchemes.hom_ext_geometricPoints
    intro Ω fieldΩ closedΩ a z
    let _ : Algebra K Ω := (Spec.preimage a).hom.toAlgebra
    have ha : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = a := Spec.map_preimage a
    let x₁ := z.left ≫ pullback.fst p p
    let x₂ := z.left ≫ pullback.snd p p
    have hx : (x₁ ≫ p) ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      calc
        _ = a := by
          have hz : z.left ≫ w = a := Over.w z
          simpa only [x₁, w, Category.assoc] using hz
        _ = _ := ha.symm
    have hxy : x₁ ≫ p = x₂ ≫ p := by
      simpa only [x₁, x₂, Category.assoc] using
        congrArg (fun t => z.left ≫ t) (pullback.condition (f := p) (g := p))
    apply Over.OverMorphism.ext
    change (z.left ≫ (pullback.fst p p ≫ m.left ≫ pY)) =
      (z.left ≫ (pullback.snd p p ≫ m.left ≫ pY))
    simpa only [x₁, x₂, pY, Category.assoc] using hvalue Ω x₁ x₂ hx hxy
  exact existsUnique_overPullback_map_of_kernelPair s m (congrArg Over.Hom.left heq)

theorem overPullbackComp_hom_left_fst_fst {S₀ S₁ S₂ : Scheme.{u}}
    (f : S₂ ⟶ S₁) (g : S₁ ⟶ S₀) (X : Over S₀) :
    ((Over.pullbackComp f g).hom.app X).left ≫
        pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g =
      pullback.fst X.hom (f ≫ g) := by
  have h := congrArg Over.Hom.left
    (conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
      ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).inv X)
  change ((Over.pullbackComp f g).hom.app X).left ≫
      (pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g) =
        𝟙 _ ≫ pullback.fst X.hom (f ≫ g) at h
  exact h.trans (Category.id_comp _)

theorem overPullbackComp_inv_left_fst {S₀ S₁ S₂ : Scheme.{u}}
    (f : S₂ ⟶ S₁) (g : S₁ ⟶ S₀) (X : Over S₀) :
    ((Over.pullbackComp f g).inv.app X).left ≫ pullback.fst X.hom (f ≫ g) =
      pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g := by
  let e := (Over.pullbackComp f g).app X
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S₂).map e.hom))
  apply (cancel_epi e.hom.left).mp
  have he : e.hom.left ≫ ((Over.pullbackComp f g).inv.app X).left = 𝟙 _ :=
    congrArg Over.Hom.left e.hom_inv_id
  rw [← Category.assoc, he, Category.id_comp]
  exact (overPullbackComp_hom_left_fst_fst f g X).symm

theorem overPullbackComp_inv_left_fst_of_comp_eq {S₀ S₁ S₂ : Scheme.{u}}
    (f : S₂ ⟶ S₁) (g : S₁ ⟶ S₀) (s : S₂ ⟶ S₀) (h : f ≫ g = s) (X : Over S₀) :
    let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
      (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h)).symm ≪≫
        Over.pullbackComp f g
    (e.inv.app X).left ≫ pullback.fst X.hom s =
      pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g := by
  subst s
  intro e
  change (((Over.pullbackComp f g).inv.app X).left ≫ 𝟙 _) ≫
      pullback.fst X.hom (f ≫ g) =
    pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g
  rw [Category.comp_id]
  exact overPullbackComp_inv_left_fst f g X

theorem overPullback_tower_map_value {S₀ S₁ S₂ : Scheme.{u}}
    (f : S₂ ⟶ S₁) (g : S₁ ⟶ S₀) (s : S₂ ⟶ S₀) (h : f ≫ g = s)
    {X Y : Over S₀}
    (mL : (Over.pullback g).obj X ⟶ (Over.pullback g).obj Y)
    (mM : (Over.pullback s).obj X ⟶ (Over.pullback s).obj Y)
    (hcompat :
      let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
        (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h)).symm ≪≫
          Over.pullbackComp f g
      (Over.pullback f).map mL = e.inv.app X ≫ mM ≫ e.hom.app Y)
    (x : S₂ ⟶ pullback X.hom g) (y : S₂ ⟶ pullback X.hom s)
    (hx : x ≫ pullback.snd X.hom g = f)
    (hy : y ≫ pullback.snd X.hom s = 𝟙 S₂)
    (hxy : x ≫ pullback.fst X.hom g = y ≫ pullback.fst X.hom s) :
    x ≫ mL.left ≫ pullback.fst Y.hom g =
      y ≫ mM.left ≫ pullback.fst Y.hom s := by
  let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
    (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h)).symm ≪≫
      Over.pullbackComp f g
  change (Over.pullback f).map mL = e.inv.app X ≫ mM ≫ e.hom.app Y at hcompat
  let z : S₂ ⟶ pullback (pullback.snd X.hom g) f :=
    pullback.lift x (𝟙 S₂) (hx.trans (Category.id_comp f).symm)
  have hz : z ≫ (e.inv.app X).left = y := by
    apply pullback.hom_ext
    · rw [Category.assoc, overPullbackComp_inv_left_fst_of_comp_eq f g s h X,
        ← Category.assoc, pullback.lift_fst, hxy]
    · have hw : (e.inv.app X).left ≫ pullback.snd X.hom s =
          pullback.snd (pullback.snd X.hom g) f := Over.w (e.inv.app X)
      rw [Category.assoc, hw, hy]
      exact pullback.lift_snd _ _ _
  have hc : (Over.pullback f).map mL ≫ e.inv.app Y = e.inv.app X ≫ mM := by
    rw [hcompat, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hp : ((Over.pullback f).map mL).left ≫
        pullback.fst (pullback.snd Y.hom g) f =
      pullback.fst (pullback.snd X.hom g) f ≫ mL.left :=
    pullback.lift_fst _ _ _
  have hv := congrArg (fun a => z ≫ a.left ≫ pullback.fst Y.hom s) hc
  change z ≫ (((Over.pullback f).map mL).left ≫ (e.inv.app Y).left) ≫
      pullback.fst Y.hom s =
    z ≫ ((e.inv.app X).left ≫ mM.left) ≫ pullback.fst Y.hom s at hv
  simp only [Category.assoc] at hv
  rw [overPullbackComp_inv_left_fst_of_comp_eq f g s h Y,
    ← Category.assoc ((Over.pullback f).map mL).left, hp] at hv
  have hzfst : z ≫ pullback.fst (pullback.snd X.hom g) f = x :=
    pullback.lift_fst _ _ _
  simpa only [← Category.assoc, hzfst, hz] using hv

theorem overPullback_tower_compat_of_eq
    {S₀ S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S₀) (s : S₂ ⟶ S₀)
    {X Y : Over S₀}
    (mL : (Over.pullback g).obj X ⟶ (Over.pullback g).obj Y)
    (mM : (Over.pullback s).obj X ⟶ (Over.pullback s).obj Y)
    (f f' : S₂ ⟶ S₁) (h : f ≫ g = s) (h' : f' ≫ g = s) (hf : f = f')
    (hc :
      let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
        (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h)).symm ≪≫
          Over.pullbackComp f g
      (Over.pullback f).map mL = e.inv.app X ≫ mM ≫ e.hom.app Y) :
    let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f' :=
      (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h')).symm ≪≫
        Over.pullbackComp f' g
    (Over.pullback f').map mL = e.inv.app X ≫ mM ≫ e.hom.app Y := by
  subst f'
  exact hc

theorem overPullback_map_value_of_tower_compat
    {S₀ S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S₀) (s : S₂ ⟶ S₀)
    {X Y : Over S₀}
    (mL : (Over.pullback g).obj X ⟶ (Over.pullback g).obj Y)
    (mM : (Over.pullback s).obj X ⟶ (Over.pullback s).obj Y)
    (hcompat : ∀ (f : S₂ ⟶ S₁) (h : f ≫ g = s),
      let e : Over.pullback s ≅ Over.pullback g ⋙ Over.pullback f :=
        (eqToIso (congrArg (fun a : S₂ ⟶ S₀ => Over.pullback a) h)).symm ≪≫
          Over.pullbackComp f g
      (Over.pullback f).map mL = e.inv.app X ≫ mM ≫ e.hom.app Y)
    (x : S₂ ⟶ pullback X.hom g) (y : S₂ ⟶ pullback X.hom s)
    (hy : y ≫ pullback.snd X.hom s = 𝟙 S₂)
    (hxy : x ≫ pullback.fst X.hom g = y ≫ pullback.fst X.hom s) :
    x ≫ mL.left ≫ pullback.fst Y.hom g =
      y ≫ mM.left ≫ pullback.fst Y.hom s := by
  let f := x ≫ pullback.snd X.hom g
  have h : f ≫ g = s := by
    calc
      f ≫ g = (x ≫ pullback.fst X.hom g) ≫ X.hom := by
        change (x ≫ pullback.snd _ _) ≫ _ = (x ≫ pullback.fst _ _) ≫ _
        rw [Category.assoc, Category.assoc, pullback.condition]
      _ = (y ≫ pullback.fst X.hom s) ≫ X.hom := congrArg (fun t => t ≫ X.hom) hxy
      _ = (y ≫ pullback.snd X.hom s) ≫ s := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
      _ = s := by rw [hy, Category.id_comp]
  exact overPullback_tower_map_value f g s h mL mM (hcompat f h) x y rfl hy hxy

theorem specMap_scalarTower_comp
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    Spec.map (CommRingCat.ofHom (algebraMap L M)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K M)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K L M]

theorem exists_algebra_tower_of_spec_triangle
    {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    (a : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L))
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K M))) :
    ∃ _ : Algebra L M, ∃ _ : IsScalarTower K L M,
      Spec.map (CommRingCat.ofHom (algebraMap L M)) = a := by
  let _ : Algebra L M := (Spec.preimage a).hom.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom (algebraMap L M)) = a := Spec.map_preimage a
  have hring : CommRingCat.ofHom (algebraMap K M) =
      CommRingCat.ofHom ((algebraMap L M).comp (algebraMap K L)) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ha, h]
  exact ⟨inferInstance, IsScalarTower.of_algebraMap_eq' (congrArg (fun t => t.hom) hring), ha⟩

theorem overPullback_field_map_value
    {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    {X Y : Over (Spec (CommRingCat.of K))}
    (mL : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj Y)
    (mM : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).obj X ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).obj Y)
    (hcompat : ∀ [Algebra L M] [IsScalarTower K L M],
      let sKL := Spec.map (CommRingCat.ofHom (algebraMap K L))
      let sLM := Spec.map (CommRingCat.ofHom (algebraMap L M))
      let sKM := Spec.map (CommRingCat.ofHom (algebraMap K M))
      let w : sLM ≫ sKL = sKM := specMap_scalarTower_comp K L M
      let e : Over.pullback sKM ≅ Over.pullback sKL ⋙ Over.pullback sLM :=
        (eqToIso (congrArg
          (fun a : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of K) => Over.pullback a) w)).symm ≪≫
            Over.pullbackComp sLM sKL
      (Over.pullback sLM).map mL = e.inv.app X ≫ mM ≫ e.hom.app Y)
    (x : Spec (CommRingCat.of M) ⟶
      pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (y : Spec (CommRingCat.of M) ⟶
      pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (hy : y ≫ pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap K M))) = 𝟙 _)
    (hxy : x ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      y ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    x ≫ mL.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      y ≫ mM.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K M))) := by
  refine overPullback_map_value_of_tower_compat
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (Spec.map (CommRingCat.ofHom (algebraMap K M))) mL mM ?_ x y hy hxy
  intro a h
  obtain ⟨algebraLM, towerKLM, ha⟩ := exists_algebra_tower_of_spec_triangle a h
  exact overPullback_tower_compat_of_eq
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (Spec.map (CommRingCat.ofHom (algebraMap K M))) mL mM
    (Spec.map (CommRingCat.ofHom (algebraMap L M))) a
    (specMap_scalarTower_comp K L M) h ha hcompat

end AlgebraicGeometry

end Src_DotTwoTorusNYLL08
