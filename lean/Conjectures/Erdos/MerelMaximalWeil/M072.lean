import Conjectures.Erdos.MerelGeometricFiber
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M015
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M061
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064

section Src_DotTwoArithmeticFrobeniusValuationDraft

open NumberField IsDedekindDomain IsLocalRing
open scoped NumberField
namespace DotTwoMerel
noncomputable section

def integersToValuationSubring
    {E Ω : Type} [Field E] [Field Ω]
    {Θ : Type*} [LinearOrderedCommGroupWithZero Θ]
    (w : Valuation Ω Θ) (i : E →+* Ω) : 𝓞 E →+* w.valuationSubring :=
  RingHom.codRestrict (i.comp (algebraMap (𝓞 E) E)) w.valuationSubring.toSubring (fun z => by
    change w (i (z : E)) ≤ 1
    apply (Valuation.valuationSubring.integers w).isIntegral_iff_v_le_one.mp
    have hz : IsIntegral ℤ (z : E) := z.property
    exact (hz.map i.toIntAlgHom).tower_top)

theorem exists_place_arithFrobAt_of_residue_reduction
    {K E k : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [Field k]
    (P : HeightOneSpectrum (𝓞 K)) (σ : E ≃ₐ[K] E) (q : ℕ)
    (lam0 : 𝓞 E →+* k)
    (hbase : ∀ z : 𝓞 K, lam0 (algebraMap (𝓞 K) (𝓞 E) z) = 0 ↔ z ∈ P.asIdeal)
    (hq : Nat.card ((𝓞 K) ⧸ P.asIdeal) = q)
    (hF : ∀ z : 𝓞 E, lam0 (RingOfIntegers.mapAlgHom σ z) = lam0 z ^ q) :
    ∃ W : HeightOneSpectrum (𝓞 E), W.under (𝓞 K) = P ∧
      (RingOfIntegers.mapAlgHom σ).IsArithFrobAt W.asIdeal := by
  let Q := RingHom.ker lam0
  have hQ : Q.under (𝓞 K) = P.asIdeal := by
    ext z
    exact hbase z
  letI : Q.LiesOver P.asIdeal := ⟨hQ.symm⟩
  let W : HeightOneSpectrum (𝓞 E) :=
    ⟨Q, RingHom.ker_isPrime lam0, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩
  refine ⟨W, HeightOneSpectrum.ext hQ, ?_⟩
  intro z
  change lam0 (RingOfIntegers.mapAlgHom σ z - z ^ Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K))) = 0
  rw [hQ, hq, map_sub, map_pow, hF, sub_self]

theorem eq_numberFieldArithFrobAt_of_unramified
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (W : HeightOneSpectrum (𝓞 E)) [Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal]
    (σ : E ≃ₐ[K] E) (hσ : (RingOfIntegers.mapAlgHom σ).IsArithFrobAt W.asIdeal) :
    σ = numberFieldArithFrobAt K E W := by
  have h := hσ.eq_of_isUnramifiedAt (numberFieldArithFrobAt_spec K E W)
    W.asIdeal.primeCompl_le_nonZeroDivisors
  apply AlgEquiv.ext
  intro z
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 E) z
  have hc (c : 𝓞 E) : σ (c : E) = numberFieldArithFrobAt K E W (c : E) :=
    congrArg (fun u : 𝓞 E => (u : E)) (DFunLike.congr_fun h c)
  rw [← hab, map_div₀, map_div₀, hc, hc]

end
end DotTwoMerel

end Src_DotTwoArithmeticFrobeniusValuationDraft

section Src_DotTwoCharZeroNativeFiberDraft

open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.CharZeroRank
noncomputable section

theorem nativeTorsionCard_eq_finrank {K : Type} [Field K]
    {X : Scheme} {f : X ⟶ Spec (.of K)} [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (n : ℕ)
    (hm : IsFinite (L.schemeNsmul n) ∧ Etale (L.schemeNsmul n)) (y : X) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc (AlgebraicClosure K)) (n : ℤ)) =
      (L.schemeNsmul n).finrank y := by
  let Ω := AlgebraicClosure K
  let k := Spec.algebraMap K Ω
  let z : Spec (.of Ω) ⟶ X := (L.one k).1
  let s : Set (Spec (.of Ω) ⟶ X) := {u | u ≫ L.schemeNsmul n = z}
  have hnsmul (x : SchemeHomOver k f) :
      (L.nsmul k n x).1 = x.1 ≫ L.schemeNsmul n := by
    have h := L.nsmul_natural f k x.1 x.2 n (RelativeGroupLaw.idPoint (f := f))
    have hi : GoodReductionJacobian.schemeHomOverComp x.1 x.2
        (RelativeGroupLaw.idPoint (f := f)) = x := Subtype.ext (Category.comp_id x.1)
    rw [hi] at h
    exact (congrArg Subtype.val h).symm
  let e₁ : (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) ≃ ↥(L.torsionSubset k n) :=
    (RelativeGroupLaw.AlgPoints.equivPoint (L := L) (hc := hc) (T := Ω)).subtypeEquiv (fun x => by
      change x ∈ Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ) ↔
        L.IsTorsionPoint k n (RelativeGroupLaw.AlgPoints.toPoint x)
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
      exact RelativeGroupLaw.AlgPoints.nsmul_eq_zero_iff n x)
  let e₂ : ↥(L.torsionSubset k n) ≃ ↥s := {
    toFun := fun x => ⟨x.1.1, by
      change x.1.1 ≫ L.schemeNsmul n = z
      rw [← hnsmul x.1]
      exact congrArg Subtype.val (show L.nsmul k n x.1 = L.one k from x.2)⟩
    invFun := fun u => by
      have hu : u.1 ≫ f = k := calc
        u.1 ≫ f = u.1 ≫ (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over]
        _ = (u.1 ≫ L.schemeNsmul n) ≫ f := (Category.assoc _ _ _).symm
        _ = z ≫ f := congrArg (fun t => t ≫ f) u.2
        _ = k := (L.one k).2
      refine ⟨⟨u.1, hu⟩, ?_⟩
      change L.nsmul k n (⟨u.1, hu⟩ : SchemeHomOver k f) = L.one k
      apply Subtype.ext
      rw [hnsmul]
      exact u.2
    left_inv := fun x => Subtype.ext (Subtype.ext rfl)
    right_inv := fun x => Subtype.ext rfl }
  letI : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  letI : IsFinite (L.schemeNsmul n) := hm.1
  letI : Etale (L.schemeNsmul n) := hm.2
  have hconst (w : X) : (L.schemeNsmul n).finrank w = (L.schemeNsmul n).finrank y :=
    (L.schemeNsmul n).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace w y
  have hCount : s.encard = ((L.schemeNsmul n).finrank y : ENat) :=
    Conjectures.Erdos.MerelGeometricFiber Ω X X (L.schemeNsmul n) hm.1 hm.2 _ hconst z
  have hnCard : Nat.card s = (L.schemeNsmul n).finrank y := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hCount, ENat.toNat_natCast]
  exact (Nat.card_congr (e₁.trans e₂)).trans hnCard
end
end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroNativeFiberDraft

section Src_DotTwoFibreGroup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
noncomputable section

def overFibreHomEquiv {B X S : Scheme.{u}}
    (j : B ⟶ S) (f : X ⟶ S) (U : Over B) :
    (U ⟶ Over.mk (pullback.snd f j)) ≃ SchemeHomOver (U.hom ≫ j) f where
  toFun q := ⟨q.left ≫ pullback.fst f j, by
    have hq : q.left ≫ pullback.snd f j = U.hom := Over.w q
    rw [Category.assoc, pullback.condition, ← Category.assoc, hq]⟩
  invFun p := Over.homMk (pullback.lift p.1 U.hom p.2) (by simp)
  left_inv q := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp
    · simpa using (Over.w q).symm
  right_inv p := by
    apply Subtype.ext
    exact pullback.lift_fst _ _ _

abbrev relativePointCommGroup {R : Type u} [CommRing R]
    {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (t : T ⟶ Spec (CommRingCat.of R)) :
    CommGroup (SchemeHomOver t f) :=
  { G.pointGroup t with mul_comm := fun x y => hc t x y }

abbrev overFibreAddCommGroup {R : Type u} [CommRing R]
    {B X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (j : B ⟶ Spec (CommRingCat.of R))
    (W : Over B) : AddCommGroup (W ⟶ Over.mk (pullback.snd f j)) := by
  letI : CommGroup (SchemeHomOver (W.hom ≫ j) f) := relativePointCommGroup G hc (W.hom ≫ j)
  exact ((overFibreHomEquiv j f W).trans Additive.ofMul).addCommGroup

theorem overFibreEquiv_add {R : Type u} [CommRing R]
    {B X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (j : B ⟶ Spec (CommRingCat.of R))
    (W : Over B) (a b : W ⟶ Over.mk (pullback.snd f j)) :
    letI := relativePointCommGroup G hc (W.hom ≫ j)
    letI := overFibreAddCommGroup G hc j W
    overFibreHomEquiv j f W (a + b) = overFibreHomEquiv j f W a * overFibreHomEquiv j f W b := by
  let e := overFibreHomEquiv j f W
  let _ := relativePointCommGroup G hc (W.hom ≫ j)
  let _ := overFibreAddCommGroup G hc j W
  exact e.apply_symm_apply (e a * e b)

theorem overFibre_add_natural {R : Type u} [CommRing R]
    {B X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (j : B ⟶ Spec (CommRingCat.of R))
    {U V : Over B} (m : U ⟶ V) (a b : V ⟶ Over.mk (pullback.snd f j)) :
    letI := overFibreAddCommGroup G hc j U
    letI := overFibreAddCommGroup G hc j V
    m ≫ (a + b) = (m ≫ a) + (m ≫ b) := by
  let _ := overFibreAddCommGroup G hc j U
  let _ := overFibreAddCommGroup G hc j V
  let _ := relativePointCommGroup G hc (U.hom ≫ j)
  let _ := relativePointCommGroup G hc (V.hom ≫ j)
  let eU := overFibreHomEquiv j f U
  let eV := overFibreHomEquiv j f V
  let r := pointRestrictionHom G (V.hom ≫ j) (U.hom ≫ j) m.left
    (by rw [← Category.assoc, Over.w m])
  have hnat (p : V ⟶ Over.mk (pullback.snd f j)) : eU (m ≫ p) = r (eV p) := by
    apply Subtype.ext
    change (m.left ≫ p.left) ≫ pullback.fst f j = m.left ≫ (p.left ≫ pullback.fst f j)
    exact Category.assoc _ _ _
  apply eU.injective
  calc
    eU (m ≫ (a + b)) = r (eV (a + b)) := hnat (a + b)
    _ = r (eV a * eV b) := congrArg (fun z => r z) (overFibreEquiv_add G hc j V a b)
    _ = r (eV a) * r (eV b) := map_mul r _ _
    _ = eU (m ≫ a) * eU (m ≫ b) := by rw [hnat a, hnat b]
    _ = eU ((m ≫ a) + (m ≫ b)) := (overFibreEquiv_add G hc j U (m ≫ a) (m ≫ b)).symm

end
end DotTwoMerel

end Src_DotTwoFibreGroup

section Src_DotTwoHenselianTorsionSpecializationDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

noncomputable section

def relativeTorsionRestrictionHom
    {R : Type} [CommRing R] {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    {T U : Scheme} (a : T ⟶ Spec (CommRingCat.of R))
    (b : U ⟶ Spec (CommRingCat.of R)) (j : U ⟶ T) (hj : j ≫ a = b) (n : ℕ) :
    let _ : CommGroup (SchemeHomOver a f) := L.pointCommGroup hc a
    let _ : CommGroup (SchemeHomOver b f) := L.pointCommGroup hc b
    (powMonoidHom n : SchemeHomOver a f →* SchemeHomOver a f).ker →*
      (powMonoidHom n : SchemeHomOver b f →* SchemeHomOver b f).ker := by
  intro aGroup bGroup
  let h := pointRestrictionHom L a b j hj
  refine {
    toFun := fun x => ⟨h x.1, ?_⟩
    map_one' := Subtype.ext h.map_one
    map_mul' := fun x y => Subtype.ext (h.map_mul x.1 y.1) }
  change (h x.1) ^ n = 1
  rw [← map_pow, show x.1 ^ n = 1 from x.2, map_one]

theorem exists_injective_henselianTorsionSpecializationHom
    {R V Ω : Type} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V]
    [HenselianLocalRing V] [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    [Etale (L.schemeNsmul n)] :
    let j := Spec.map (CommRingCat.ofHom (algebraMap V Ω))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))
    (∀ y : SchemeHomOver (j ≫ t) f, L.IsTorsionPoint (j ≫ t) n y →
        ∃ x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ j ≫ x.1 = y.1) →
    let _ : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
    let _ : CommGroup (SchemeHomOver (j ≫ t) f) := L.pointCommGroup hc (j ≫ t)
    let _ : CommGroup (SchemeHomOver (r ≫ t) f) := L.pointCommGroup hc (r ≫ t)
    let gen := relativeTorsionRestrictionHom L hc t (j ≫ t) j rfl n
    let red := relativeTorsionRestrictionHom L hc t (r ≫ t) r rfl n
    ∃ s : (powMonoidHom n : SchemeHomOver (j ≫ t) f →* _).ker →*
        (powMonoidHom n : SchemeHomOver (r ≫ t) f →* _).ker,
      Function.Injective s ∧ s.comp gen = red := by
  intro j r hLift vGroup gGroup rGroup gen red
  have hg : Function.Injective gen := by
    intro x y h
    apply Subtype.ext
    apply relative_valuation_generic_restriction_injective (Ω := Ω) t
    exact congrArg Subtype.val h
  have hgs : Function.Surjective gen := by
    intro y
    have hy : L.IsTorsionPoint (j ≫ t) n y.1 := by
      rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow]
      exact y.2
    obtain ⟨x, hxt, hxy⟩ := hLift y.1 hy
    have hx : x ^ n = 1 := by
      rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow] at hxt
      exact hxt
    exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext hxy)⟩
  have hr : Function.Injective red := by
    intro x y h
    have hx : L.IsTorsionPoint t n x.1 := by
      rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow]
      exact x.2
    have hy : L.IsTorsionPoint t n y.1 := by
      rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow]
      exact y.2
    have hxred : L.IsTorsionPoint (r ≫ t) n (red x).1 := by
      rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow]
      exact (red x).2
    obtain ⟨z, _, hz⟩ := henselianRelativeTorsion_residue_existsUnique L t n (red x).1 hxred
    have he : r ≫ y.1.1 = (red x).1.1 :=
      congrArg (fun a : (powMonoidHom n : SchemeHomOver (r ≫ t) f →* _).ker =>
        a.1.1) h.symm
    exact Subtype.ext ((hz x.1 ⟨hx, rfl⟩).trans (hz y.1 ⟨hy, he⟩).symm)
  let e := MulEquiv.ofBijective gen ⟨hg, hgs⟩
  refine ⟨red.comp e.symm.toMonoidHom, hr.comp e.symm.injective, ?_⟩
  apply MonoidHom.ext
  intro x
  change red (e.symm (e x)) = red x
  rw [e.symm_apply_apply]

end

end DotTwoMerel

end Src_DotTwoHenselianTorsionSpecializationDraft

section Src_DotTwoNYLLUFDStalk

open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace DotTwoMerel.CharZeroRank
universe u

theorem smooth_stalk_isRegularRing {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) : IsRegularRing (X.presheaf.stalk x) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rw [isRegularRing_iff]
  intro P hP
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, V)
  let S := X.presheaf.stalk x
  letI : Algebra R S := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  letI : IsLocalization.AtPrime S (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  let T := Localization.AtPrime P
  letI : IsScalarTower R S T := inferInstance
  let q : Ideal R := P.comap (algebraMap R S)
  letI hq : q.IsPrime := Ideal.IsPrime.comap _
  letI : IsLocalization.AtPrime T q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (S := S) T P
  let y : X := hV.fromSpec ⟨q, hq⟩
  have hyV : y ∈ V := hV.range_fromSpec.le ⟨_, rfl⟩
  letI : Algebra R (X.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyV⟩ : V)
  letI : IsLocalization.AtPrime (X.presheaf.stalk y) q := hV.isLocalization_stalk' ⟨q, hq⟩ hyV
  let e : T ≃ₐ[R] X.presheaf.stalk y := IsLocalization.algEquiv q.primeCompl T (X.presheaf.stalk y)
  letI : IsRegularLocalRing (X.presheaf.stalk y) := Smooth.isRegularLocalRing_stalk (f := f) y
  exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

theorem smooth_stalk_ufd_NYLL {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  letI : IsRegularRing (X.presheaf.stalk x) := smooth_stalk_isRegularRing f x
  letI : IsDomain (X.presheaf.stalk x) := (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field f x).1
  exact IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing _

end DotTwoMerel.CharZeroRank

end Src_DotTwoNYLLUFDStalk

section Src_DotTwoNeronPort150

section

namespace GoodReductionJacobian.RelativeGroupLaw

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

universe u

theorem smooth_of_geometricallyReduced_of_locallyOfFiniteType
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    [GeometricallyReduced f] [LocallyOfFiniteType f] (G : RelativeGroupLaw K f) :
    Smooth f := by
  let : GrpObj (Over.mk f) := G.grpObjOverMk
  exact smooth_of_grpObj f

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem exists_smoothOfRelativeDimension_of_smooth
    {K : Type u} [Field K] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of K)} [Smooth g]
    (L : RelativeGroupLaw K g) :
    ∃ d : ℕ, SmoothOfRelativeDimension d g :=
  L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem smoothOfRelativeDimension_of_isPullback_action_of_surjective
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} [Nonempty N] (i : N ⟶ G) [IsClosedImmersion i]
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q) (hq : q ≫ fQ = f)
    [Flat q] [LocallyOfFinitePresentation q] [Surjective q] [QuasiCompact q]
    (hR : IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q) :
    SmoothOfRelativeDimension h q ∧ SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g := by
  have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension h) :=
    smoothOfRelativeDimension_isStableUnderBaseChange h
  have h1 : SmoothOfRelativeDimension h (pullback.snd (i ≫ f) f) :=
    hbc.of_isPullback (IsPullback.of_hasPullback (i ≫ f) f) inferInstance
  have hq' : SmoothOfRelativeDimension h q :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isPullback_of_flat_of_surjective h hR
  have : Nonempty G := Nonempty.map i.base inferInstance
  have : SmoothOfRelativeDimension g (q ≫ fQ) := by rw [hq]; infer_instance
  have : SmoothOfRelativeDimension h q := hq'
  obtain ⟨hQ, hle⟩ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_comp_of_surjective_of_field fQ q g h
  exact ⟨hq', hQ, hle⟩

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronPort150

section Src_DotTwoNeronPort226

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_exists_idealPowSub_eq_bot

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace G4T

universe u

theorem support_vanishingIdeal {V : Scheme.{u}} (Z : Closeds V) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

section Terminates

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem basicOpen_disjoint_of_mem_vanishingIdeal (Y : Closeds V)
    (U : V.affineOpens) (f : Γ(V, U.1))
    (hf : f ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U) :
    ((V.basicOpen f : V.Opens) : Set V) ∩ Y = ∅ := by
  set iY := (Scheme.IdealSheafData.vanishingIdeal Y).subschemeι
  have hpre : iY ⁻¹ᵁ V.basicOpen f = ⊥ := by
    rw [Scheme.preimage_basicOpen,
      show (iY.app U.1).hom f = 0 from
        (idealSections_eq_ideal (Scheme.IdealSheafData.vanishingIdeal Y) U ▸ hf :
          f ∈ idealSections (Scheme.IdealSheafData.vanishingIdeal Y) U.1),
      Scheme.basicOpen_zero]
  have hrange : Set.range iY.base = (Y : Set V) :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (congrArg SetLike.coe (support_vanishingIdeal Y))
  refine Set.eq_empty_of_forall_notMem fun x ⟨hxD, hxY⟩ => ?_
  obtain ⟨z, rfl⟩ := hrange ▸ hxY
  exact (congrArg (z ∈ ·) (congrArg SetLike.coe hpre)).mp hxD

theorem exists_idealPowSub_eq_bot [IsLocallyNoetherian V] (Y : Closeds V)
    (F : OModulePresheaf π) (hFc : OModulePresheaf.IsCoherent F)
    (hFq : OModulePresheaf.IsQuasicoherent F) (hFs : OModulePresheaf.SupportedIn F Y)
    (U : V.affineOpens) :
    ∃ N, idealPowSub π (Scheme.IdealSheafData.vanishingIdeal Y) F N U.1 = ⊥ := by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  have := IsLocallyNoetherian.component_noetherian U
  set I := Scheme.IdealSheafData.vanishingIdeal Y
  set ann : Ideal Γ(V, U.1) := Module.annihilator Γ(V, U.1) (F.obj U.1)
  have hrad : I.ideal U ≤ ann.radical := fun f hf => by
    have hDdisj := basicOpen_disjoint_of_mem_vanishingIdeal Y U f hf
    have := hFs ⟨V.basicOpen f, U.2.basicOpen f⟩ hDdisj
    have hann : ∀ y : F.obj U.1, ∃ n, (f ^ n : Γ(V, U.1)) • y = 0 :=
      fun y => (hFq U f).2 y (Subsingleton.elim _ _)
    obtain ⟨s, hs⟩ := Module.finite_def.mp (hFc U)
    choose ny hny using fun y : s => hann y
    refine ⟨s.attach.sup ny, Module.mem_annihilator.mpr fun y => ?_⟩
    have hy : y ∈ Submodule.span Γ(V, U.1) s := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      have hle : ny ⟨z, hz⟩ ≤ s.attach.sup ny := Finset.le_sup (Finset.mem_attach s ⟨z, hz⟩)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hny ⟨z, hz⟩, smul_zero]
    · exact smul_zero _
    · exact fun _ _ _ _ ha hb => by rw [smul_add, ha, hb, add_zero]
    · exact fun c z _ hz => by rw [smul_comm, hz, smul_zero]
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨N, le_bot_iff.mp fun x hx => ?_⟩
  rw [idealPowSub, Submodule.restrictScalars_mem,
    idealSections_eq_ideal] at hx
  exact Submodule.smul_induction_on hx
    (fun a ha z _ => (Module.mem_annihilator.mp (hN ha) z) ▸ Submodule.zero_mem _)
    (fun _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)

end Terminates

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_exists_idealPowSub_eq_bot
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_exists_idealPowSub_eq_bot
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry OModulePresheaf_exists_idealPowSub_eq_bot.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.exists_idealPowSub_eq_bot {R : Type u} [CommRing
    R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsLocallyNoetherian V] (Y :
    TopologicalSpace.Closeds V) (F : OModulePresheaf π) (hFc : F.IsCoherent) (hFq :
    F.IsQuasicoherent) (hFs : F.SupportedIn Y) (U : V.affineOpens) : ∃ N : ℕ,
    OModulePresheaf.idealPowSub π (Scheme.IdealSheafData.vanishingIdeal Y) F N U.1 = ⊥ :=
  AlgebraicGeometry.OModulePresheaf.G4T.exists_idealPowSub_eq_bot π Y F hFc hFq hFs U
end
end ProofImplementation

end Src_DotTwoNeronPort226

section Src_DotTwoNeronPort228

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isCoherent_idealPowQuot

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace G4T

universe u

section Closure

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem isCoherent_idealPowQuot [IsLocallyNoetherian V] (I : V.IdealSheafData)
    (F : OModulePresheaf π) (k : ℕ) (hFc : OModulePresheaf.IsCoherent F) :
    OModulePresheaf.IsCoherent (idealPowQuot π I F k) := fun U => by
  let : Module R Γ(V, U.1) :=
    (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule
  have : IsScalarTower R Γ(V, U.1) (F.obj U.1) := F.isScalarTower U.1
  have : IsNoetherianRing Γ(V, U.1) := IsLocallyNoetherian.component_noetherian U
  have : Module.Finite Γ(V, U.1) (F.obj U.1) := hFc U
  have hNoetherian : IsNoetherian Γ(V, U.1) (F.obj U.1) :=
    isNoetherian_of_isNoetherianRing_of_finite Γ(V, U.1) (F.obj U.1)
  have : Module.Finite Γ(V, U.1) ((idealPow π I F k).obj U.1) := by
    change Module.Finite Γ(V, U.1)
      ↥((idealSections I U.1 ^ k • (⊤ : Submodule Γ(V, U.1) (F.obj U.1))) :
        Submodule Γ(V, U.1) (F.obj U.1))
    have : IsNoetherian Γ(V, U.1)
        ↥((idealSections I U.1 ^ k • (⊤ : Submodule Γ(V, U.1) (F.obj U.1))) :
          Submodule Γ(V, U.1) (F.obj U.1)) :=
      isNoetherian_of_submodule_of_noetherian Γ(V, U.1) (F.obj U.1)
        (idealSections I U.1 ^ k • (⊤ : Submodule Γ(V, U.1) (F.obj U.1))) hNoetherian
    exact Module.IsNoetherian.finite _ _
  exact Module.Finite.of_surjective ((idealPowSES π I F k).proj.appSections U)
    ((idealPowSES π I F k).surjective U)

end Closure

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_isCoherent_idealPowQuot
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isCoherent_idealPowQuot
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry OModulePresheaf_isCoherent_idealPowQuot.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.isCoherent_idealPowQuot {R : Type u} [CommRing R]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsLocallyNoetherian V] (I : V.IdealSheafData) (F :
    OModulePresheaf π) (k : ℕ) (hFc : F.IsCoherent) : (OModulePresheaf.idealPowQuot π I F
    k).IsCoherent :=
  AlgebraicGeometry.OModulePresheaf.G4T.isCoherent_idealPowQuot π I F k hFc
end
end ProofImplementation

end Src_DotTwoNeronPort228

section Src_DotTwoNeronPort229

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isQuasicoherent_idealPow

open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace G4T

universe u

section Closure

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem isQuasicoherent_idealPow (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (idealPow π I F k) := fun U f => by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π (V.basicOpen f)).toModule; have :=
    F.isScalarTower (V.basicOpen f)
  let : Algebra Γ(V, U.1) Γ(V, V.basicOpen f) :=
    (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom.toAlgebra
  have := U.2.isLocalization_basicOpen f
  have hmap : idealSections I (V.basicOpen f) ^ k
      = (I.ideal U ^ k).map (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom := by
    rw [idealSections_eq_ideal (V := V) I ⟨V.basicOpen f, U.2.basicOpen f⟩,
      ← I.map_ideal (U := ⟨V.basicOpen f, U.2.basicOpen f⟩) (V := U) (V.basicOpen_le f),
      Ideal.map_pow]
    rfl
  set ρ := (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom
  have halg : algebraMap (V.presheaf.obj (Opposite.op (U.1))) (V.presheaf.obj (Opposite.op
    (V.basicOpen f))) = ρ := rfl
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hxv : (idealPowSub π I F k (V.basicOpen f)).subtype x
        ∈ (I.ideal U ^ k).map ρ • (⊤ : Submodule Γ(V, V.basicOpen f) (F.obj (V.basicOpen f))) :=
      hmap ▸ x.2
    suffices hsurj : ∀ v : F.obj (V.basicOpen f), v ∈ (I.ideal U ^ k).map ρ • ⊤ →
        ∃ (n : ℕ) (w : F.obj U.1), w ∈ idealPowSub π I F k U.1
          ∧ F.res (V.basicOpen_le f) w = ρ (f ^ n) • v by
      obtain ⟨n, w, hw, hwv⟩ := hsurj _ hxv
      exact ⟨n, ⟨w, hw⟩, Subtype.ext hwv⟩
    intro v hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro a ha z _
      obtain ⟨⟨⟨b, hb⟩, ⟨_, m, rfl⟩⟩, habm⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (.powers f) Γ(V, V.basicOpen f)).mp ha
      simp only [halg] at habm
      obtain ⟨n₀, w₀, hw₀⟩ := (hFq U f).1 z
      refine ⟨m + n₀, b • w₀, ?_, ?_⟩
      · rw [idealPowSub, Submodule.restrictScalars_mem,
          idealSections_eq_ideal]
        exact Submodule.smul_mem_smul hb trivial
      · have hρb : ρ b = a * ρ (f ^ m) := habm.symm
        have hscal : ρ b * ρ (f ^ n₀) = ρ (f ^ (m + n₀)) * a := by
          rw [hρb, mul_comm _ a, mul_assoc, ← ρ.map_mul, ← pow_add]
        calc F.res (V.basicOpen_le f) (b • w₀)
            = ρ b • ρ (f ^ n₀) • z := by rw [F.res_smul, hw₀]
          _ = (ρ b * ρ (f ^ n₀)) • z := (mul_smul _ _ z).symm
          _ = (ρ (f ^ (m + n₀)) * a) • z := by rw [hscal]
          _ = ρ (f ^ (m + n₀)) • a • z := mul_smul _ _ z
    · rintro v₁ v₂ ⟨n₁, w₁, hw₁, hv₁⟩ ⟨n₂, w₂, hw₂, hv₂⟩
      refine ⟨max n₁ n₂, f ^ (max n₁ n₂ - n₁) • w₁ + f ^ (max n₁ n₂ - n₂) • w₂, add_mem (idealPowSub_smul_mem π I F k U.1 _ _ hw₁)
          (idealPowSub_smul_mem π I F k U.1 _ _ hw₂), ?_⟩
      rw [map_add, F.res_smul, F.res_smul, hv₁, hv₂, smul_add,
        ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
        ← pow_add, ← pow_add, Nat.sub_add_cancel (le_max_left _ _),
        Nat.sub_add_cancel (le_max_right _ _)]
  · have hy' : F.res (V.basicOpen_le f) ((idealPowSub π I F k U.1).subtype y)
        = 0 := congrArg (idealPowSub π I F k (V.basicOpen f)).subtype hy
    obtain ⟨n, hn⟩ := (hFq U f).2 _ hy'
    exact ⟨n, Subtype.ext hn⟩

end Closure

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_isQuasicoherent_idealPow
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isQuasicoherent_idealPow
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

universe u

open AlgebraicGeometry AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.isQuasicoherent_idealPow {R : Type u} [CommRing R]
  {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
  (hFq : F.IsQuasicoherent) : (OModulePresheaf.idealPow π I F k).IsQuasicoherent :=
  AlgebraicGeometry.OModulePresheaf.G4T.isQuasicoherent_idealPow π I F k hFq
end

end Src_DotTwoNeronPort229

section Src_DotTwoNeronPort231

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_supportedIn_idealPowQuot

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace G4T

universe u

section Closure

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem supportedIn_idealPowQuot (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    {Y : Closeds V} (hFs : OModulePresheaf.SupportedIn F Y) :
    OModulePresheaf.SupportedIn (idealPowQuot π I F k) Y := fun U hU => by
  have := hFs U hU
  have : Subsingleton ((idealPow π I F k).obj U.1) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun a b => by
    obtain ⟨a', rfl⟩ := (idealPowSuccSub π I F k U.1).mkQ_surjective a
    obtain ⟨b', rfl⟩ := (idealPowSuccSub π I F k U.1).mkQ_surjective b
    exact congrArg _ (Subsingleton.elim a' b')⟩

end Closure

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_supportedIn_idealPowQuot
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_supportedIn_idealPowQuot
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry OModulePresheaf_supportedIn_idealPowQuot.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.supportedIn_idealPowQuot {R : Type u} [CommRing
    R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (I : V.IdealSheafData) (F : OModulePresheaf π) (k :
    ℕ) {Y : TopologicalSpace.Closeds V} (hFs : F.SupportedIn Y) : (OModulePresheaf.idealPowQuot π
    I F k).SupportedIn Y :=
  AlgebraicGeometry.OModulePresheaf.G4T.supportedIn_idealPowQuot π I F k hFs
end
end ProofImplementation

end Src_DotTwoNeronPort231

section Src_DotTwoNeronPort238

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace AlgebraicGeometry.OModulePresheaf.Leray

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem map_iInf_fin {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (U : Fin (n + 1) → Y.Opens) :
    (TopologicalSpace.Opens.map f.base).obj (⨅ j, U j) = ⨅ j, (TopologicalSpace.Opens.map
      f.base).obj (U j) := by
  have hsplit : ∀ {α : Type u} [CompleteLattice α] {m : ℕ} (g : Fin (m + 2) → α),
      (⨅ j : Fin (m + 2), g j) = g 0 ⊓ (⨅ j : Fin (m + 1), g j.succ) := fun g =>
    le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
      (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
  induction n with
  | zero => simp only [show (⨅ j : Fin 1, U j) = U 0 from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl),
      show (⨅ j : Fin 1, (TopologicalSpace.Opens.map f.base).obj (U j)) =
        (TopologicalSpace.Opens.map f.base).obj (U 0) from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)]
  | succ m ih =>
    rw [hsplit U, show (TopologicalSpace.Opens.map f.base).obj (U 0 ⊓ (⨅ j : Fin (m + 1), U j.succ))
        = (TopologicalSpace.Opens.map f.base).obj (U 0) ⊓ (TopologicalSpace.Opens.map f.base).obj
          (⨅ j : Fin (m + 1), U j.succ)
      from rfl, ih (fun j => U j.succ), hsplit (fun j => (TopologicalSpace.Opens.map f.base).obj
        (U j))]

section DblCpx

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

theorem dV_sq (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    dV p πZ K K' a (b + 1) ∘ₗ dV p πZ K K' a b = 0 := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun x => (biC_uncurry p πZ K K' a (b + 2)).injective (funext fun σ => ?_)
  have h₁ := dV_uncurry p πZ K K' a (b + 1) (dV p πZ K K' a b x) σ
  rw [dV_uncurry p πZ K K' a b x σ, relAltd_eq_d, relAltd_eq_d] at h₁
  exact (h₁.trans (OModulePresheaf.d_comp_d_apply (pushOpen p πZ (K.inter σ)) K' b _)).trans
    (congrFun (map_zero (biC_uncurry p πZ K K' a (b + 2))) σ).symm

theorem dH_sq (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    dH p πZ K K' (a + 1) b ∘ₗ dH p πZ K K' a b = 0 := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun x => (biC_uncurry' p πZ K K' (a + 2) b).injective (funext fun τ => ?_)
  have h₁ := dH_uncurry p πZ K K' (a + 1) b (dH p πZ K K' a b x) τ
  rw [dH_uncurry p πZ K K' a b x τ] at h₁
  exact (h₁.trans (OModulePresheaf.d_comp_d_apply (pullOpen p πZ (K'.inter τ)) K a _)).trans
    (congrFun (map_zero (biC_uncurry' p πZ K K' (a + 2) b)) τ).symm

theorem dHV_comm (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    dV p πZ K K' (a + 1) b ∘ₗ dH p πZ K K' a b = dH p πZ K K' a (b + 1) ∘ₗ dV p πZ K K' a b := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun x => funext fun στ => ?_
  simp only [LinearMap.comp_apply, dH_apply', dV_apply', map_sum, map_zsmul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  erw [Scheme.TwoAffineOpenCover.res_res, Scheme.TwoAffineOpenCover.res_res]

def LerayDblCpx : DoubleComplex.Bounded R :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { C := biC p πZ K K'
    dH := dH p πZ K K'
    dV := dV p πZ K K'
    dH_sq := dH_sq p πZ K K'
    dV_sq := dV_sq p πZ K K'
    dHV_comm := dHV_comm p πZ K K'
    N := max (Fintype.card K.ι) (Fintype.card K'.ι)
    hBound := biC_subsingleton p πZ K K' }

theorem LerayDblCpx_C (a b : ℕ) : (LerayDblCpx p πZ K K').C a b = biC p πZ K K' a b := rfl
theorem LerayDblCpx_N : (LerayDblCpx p πZ K K').N = max (Fintype.card K.ι) (Fintype.card K'.ι) :=
    rfl
theorem LerayDblCpx_dH (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (LerayDblCpx p πZ K K').dH a b = dH p πZ K K' a b := rfl
theorem LerayDblCpx_dV (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (LerayDblCpx p πZ K K').dV a b = dV p πZ K K' a b := rfl

def biAug (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (OModulePresheaf.unit (p ≫ πZ)).cochain K' b →ₗ[R] biC p πZ K K' 0 b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun στ => Scheme.OrderedAffineCoverOf.res (p ≫ πZ) inf_le_left ∘ₗ LinearMap.proj στ.2

theorem biAug_apply (b : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' b) (στ : BiIdx K K' 0
    b) :
    biAug p πZ K K' b y στ
      = (V'.presheaf.map (homOfLE (inf_le_left : biOpen p K K' 0 b στ.1 στ.2 ≤ K'.inter
        στ.2)).op).hom (y στ.2) :=
  rfl

end DblCpx

section RelAug

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) (K' : Scheme.OrderedAffineCover V') (U :
  Z.Opens)

def relAug :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (pullOpen p πZ (⊤ : V'.Opens)).obj U →ₗ[R] relAltC p πZ K' U 0 :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun _ => Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inf_le_inf_right _ le_top)

theorem relAug_apply (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U) (τ : K'.Idx 0) :
    relAug p πZ K' U w τ
      = (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
          (le_top : K'.inter τ ≤ ⊤))).op).hom w :=
  rfl

end RelAug

section RowCover

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] [IsSeparated (p ≫ πZ)]
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

def rowCoverOf {q : ℕ} (τ : K'.Idx q) : V'.OrderedAffineCoverOf (K'.inter τ) where
  ι := K.ι
  U i := K'.inter τ ⊓ (Opens.map p.base).obj (K.U i)
  isAffineOpen i := Scheme.OrderedAffineCover.fiberAffineOpen p πZ
    (Scheme.OrderedAffineCover.isAffineOpen_inter (p ≫ πZ) K' τ) (K.isAffineOpen i)
  le _ := inf_le_left
  iSup_eq := le_antisymm (iSup_le fun _ => inf_le_left) fun x hx =>
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (show p.base x ∈ ⨆ i, K.U i from K.iSup_eq_top.symm ▸ trivial)
    Opens.mem_iSup.mpr ⟨i, hx, hi⟩

theorem rowCoverOf_U {q : ℕ} (τ : K'.Idx q) (i : K.ι) :
    (rowCoverOf p πZ K K' τ).U i = K'.inter τ ⊓ (Opens.map p.base).obj (K.U i) := rfl

theorem inter_rowCoverOf {a b : ℕ} (τ : K'.Idx b) (σ : (rowCoverOf p πZ K K' τ).Idx a) :
    (rowCoverOf p πZ K K' τ).inter σ = biOpen p K K' a b σ τ := by
  change (⨅ j, K'.inter τ ⊓ (Opens.map p.base).obj (K.U (σ.1 j)))
    = K'.inter τ ⊓ (Opens.map p.base).obj (⨅ j, K.U (σ.1 j))
  rw [map_iInf_fin p (fun j => K.U (σ.1 j)), ← inf_iInf]

end RowCover

section RestrictToPreimage

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] (K' :
  Scheme.OrderedAffineCover V')

theorem inter_restrictToPreimage {U : Z.Opens} (hU : IsAffineOpen U) {b : ℕ}
    (τ : (restrictToPreimage p πZ K' hU).Idx b) :
    (restrictToPreimage p πZ K' hU).inter τ = K'.inter τ ⊓ (Opens.map p.base).obj U := by
  change (⨅ j, K'.U (τ.1 j) ⊓ (Opens.map p.base).obj U) = (⨅ j, K'.U (τ.1 j)) ⊓ (Opens.map
    p.base).obj U
  exact le_antisymm (le_inf (iInf_mono fun _ => inf_le_left) ((iInf_le _ 0).trans inf_le_right))
    (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

end RestrictToPreimage

end AlgebraicGeometry.OModulePresheaf.Leray

end

end Src_DotTwoNeronPort238

section Src_DotTwoNeronPort265

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_Leray_isQuasicoherent_relHPresheaf_chow

noncomputable section

universe u

open CategoryTheory
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray

private noncomputable local instance s5GradedAlgebra1 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

section Local

variable {R : Type u} [CommRing R]

theorem res_res' {V : Scheme.{u}} {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃) (x : Γ(V,
    O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem res_refl' {V : Scheme.{u}} {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem algebraOfHom_compat {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) (W : V.Opens) :
    ∀ c, letI := Scheme.TwoAffineOpenCover.algebraOfHom π W
      algebraMap R Γ(V, W) c = (V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) :=
  fun _ => rfl

theorem specMap_algebraMap_eq_fromSpec_comp {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom f U
  have halg : CommRingCat.ofHom (algebraMap R Γ(X, U))
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (le_top : U ≤ f ⁻¹ᵁ ⊤) := rfl
  rw [halg, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
      (le_top : U ≤ f ⁻¹ᵁ ⊤)]

theorem isNoeth_of_proper [IsNoetherianRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (CommRingCat.of R)) [IsProper π] : IsNoetherian V := by
  have : LocallyOfFiniteType π := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

end Local

section RelHPresheafChow

variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (CommRingCat.of R)) (D : ChowDatumProj πZ)

theorem isQuasicoherent_relHPresheaf_chow' [IsSeparated πZ] (b : ℕ) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).IsQuasicoherent := by
  have : IsClosedImmersion D.ιN := D.hιN_closed
  have : IsSeparated (D.p ≫ πZ) := inferInstance
  set K' := ProjSpace.stdCoverPullback D.ιN
  let : ∀ O : D.V'.Opens, Module R Γ(D.V', O) := Scheme.OrderedAffineCoverOf.moduleSections (D.p ≫
    πZ)
  intro U f
  set g : ∀ {q} (τ : K'.Idx q),
      Γ(D.V', K'.inter τ ⊓ (Opens.map D.p.base).obj U.1) := fun τ =>
    (D.p.appLE U.1 (K'.inter τ ⊓ (Opens.map D.p.base).obj U.1) inf_le_right).hom f
  have hbo : ∀ {q} (τ : K'.Idx q),
      D.V'.basicOpen (g τ) = K'.inter τ
        ⊓ (Opens.map D.p.base).obj (Z.basicOpen f) := fun τ => by
    rw [show g τ = (D.V'.presheaf.map (homOfLE inf_le_right).op).hom ((D.p.app U.1).hom f) from rfl,
      Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
      inf_assoc, inf_eq_right.mpr ((Opens.map D.p.base).monotone (Z.basicOpen_le f))]
  have haff : ∀ {q} (τ : K'.Idx q),
      IsAffineOpen (K'.inter τ ⊓ (Opens.map D.p.base).obj U.1) := fun τ =>
    Scheme.OrderedAffineCover.fiberAffineOpen D.p πZ (K'.isAffineOpen_inter (D.p ≫ πZ) τ) U.2
  let resC : ∀ q, relAltC D.p πZ K' U.1 q
      →ₗ[R] relAltC D.p πZ K' (Z.basicOpen f) q := fun q =>
    relRes D.p πZ K' (Z.basicOpen_le f) q
  have hres_d : ∀ q, resC (q + 1) ∘ₗ relAltd D.p πZ K' U.1 q
      = relAltd D.p πZ K' (Z.basicOpen f) q ∘ₗ resC q := fun q =>
    relRes_comm D.p πZ K' (Z.basicOpen_le f) q
  have hres_smul : ∀ q (a : Γ(Z, U.1)) (y : relAltC D.p πZ K' U.1 q),
      resC q (a • y) = (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom a • resC q y :=
    fun q a y => funext fun τ =>
      (pullOpen D.p πZ (K'.inter τ)).res_smul
        (Z.basicOpen_le f) a (y τ)
  have hCsurj : ∀ q (x : relAltC D.p πZ K' (Z.basicOpen f) q),
      ∃ (N : ℕ) (y : relAltC D.p πZ K' U.1 q),
        resC q y = (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom (f ^ N) • x := by
    intro q x
    have hex : ∀ (τ : K'.Idx q)
        (x' : Γ(D.V', K'.inter τ ⊓ (Opens.map D.p.base).obj (Z.basicOpen f))),
        ∃ (n : ℕ) (a : Γ(D.V', K'.inter τ ⊓ (Opens.map D.p.base).obj U.1)),
        (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
            ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom a
          = (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
              ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom (g τ) ^ n * x' :=
      fun τ x' => by
      have := (haff τ).isLocalization_basicOpen (g τ)
      obtain ⟨⟨a, _, n, rfl⟩, ha⟩ :=
        IsLocalization.surj (S := Γ(D.V', D.V'.basicOpen (g τ))) (.powers (g τ))
          ((D.V'.presheaf.map (homOfLE (hbo τ).le).op).hom x')
      have ha' : (D.V'.presheaf.map (homOfLE (D.V'.basicOpen_le (g τ))).op).hom a
          = (D.V'.presheaf.map (homOfLE (hbo τ).le).op).hom x'
            * (D.V'.presheaf.map (homOfLE (D.V'.basicOpen_le (g τ))).op).hom (g τ ^ n) := ha.symm
      refine ⟨n, a, ?_⟩
      rw [← res_res' (hbo τ).ge (D.V'.basicOpen_le (g τ)),
        ← res_res' (hbo τ).ge (D.V'.basicOpen_le (g τ)), ha',
        map_mul, res_res', res_refl', map_pow, map_pow,
        res_res', mul_comm]
    choose n a ha using fun τ => hex τ (x τ)
    refine ⟨Finset.univ.sup n, fun τ => g τ ^ (Finset.univ.sup n - n τ) * a τ, funext fun τ => ?_⟩
    have hcore : ∀ (x' : Γ(D.V', K'.inter τ
        ⊓ (Opens.map D.p.base).obj (Z.basicOpen f))),
        (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
            ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom
            (g τ ^ (Finset.univ.sup n - n τ) * a τ)
          = (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
              ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom
              (g τ) ^ Finset.univ.sup n * x'
          → (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
              ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom
              (g τ ^ (Finset.univ.sup n - n τ) * a τ)
            = (D.p.appLE (Z.basicOpen f) (K'.inter τ
                  ⊓ (Opens.map D.p.base).obj (Z.basicOpen f)) inf_le_right).hom
                ((Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom (f ^ Finset.univ.sup n))
              * x' := fun x' hx' => hx'.trans (congrArg (· * x') (by
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← Scheme.Hom.appLE_map _ inf_le_right
          (homOfLE (inf_le_inf_left _ ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op,
        CommRingCat.comp_apply, map_pow, map_pow])).symm
    exact hcore (x τ) (by
      erw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ τ))])
  have hCann : ∀ q (y : relAltC D.p πZ K' U.1 q), resC q y = 0 →
      ∃ M : ℕ, (f ^ M : Γ(Z, U.1)) • y = 0 := by
    intro q y hy
    have hex : ∀ (τ : K'.Idx q)
        (y' : Γ(D.V', K'.inter τ ⊓ (Opens.map D.p.base).obj U.1)),
        (D.V'.presheaf.map (homOfLE (inf_le_inf_left _
            ((Opens.map D.p.base).monotone (Z.basicOpen_le f)))).op).hom y' = 0 →
        ∃ m, g τ ^ m * y' = 0 := fun τ y' hy' => by
      have := (haff τ).isLocalization_basicOpen (g τ)
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (S := Γ(D.V', D.V'.basicOpen (g τ)))
          (.powers (g τ)) y').mp (by
          rw [show algebraMap _ _ y'
            = (D.V'.presheaf.map (homOfLE (D.V'.basicOpen_le (g τ))).op).hom y' from rfl,
            ← res_res' (hbo τ).le (inf_le_inf_left _
              ((Opens.map D.p.base).monotone (Z.basicOpen_le f))), hy', map_zero])
      exact ⟨m, hm⟩
    choose m hm using fun τ => hex τ (y τ) (congrFun hy τ)
    refine ⟨Finset.univ.sup m, funext fun τ => ?_⟩
    have hcore : ∀ (y' : Γ(D.V', K'.inter τ ⊓ (Opens.map D.p.base).obj U.1)),
        g τ ^ m τ * y' = 0 →
        (D.p.appLE U.1 _ inf_le_right).hom (f ^ Finset.univ.sup m) * y' = 0 := fun y' hy0 => by
      rw [map_pow, ← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ τ)), pow_add,
        mul_assoc, hy0, mul_zero]
    exact hcore (y τ) (hm τ)
  refine ⟨fun x => x.inductionOn' fun x₀ => ?_, fun y => y.inductionOn' fun y₀ hy => ?_⟩
  · obtain ⟨N, y, hyN⟩ := hCsurj b x₀.1
    obtain ⟨M, hM⟩ := hCann (b + 1) (relAltd D.p πZ K' U.1 b y) (by
      rw [← LinearMap.comp_apply, hres_d, LinearMap.comp_apply, hyN,
        relAltd_Γsmul, LinearMap.mem_ker.mp x₀.2, smul_zero])
    refine ⟨M + N, Submodule.Quotient.mk ⟨(f ^ M : Γ(Z, U.1)) • y, LinearMap.mem_ker.mpr
      ((relAltd_Γsmul D.p πZ K' U.1 b _ y).trans hM)⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext
        (show resC b ((f ^ M : Γ(Z, U.1)) • y) = _ from ?_))⟩
    simp only [hres_smul, hyN, map_pow, smul_smul, ← pow_add]; rfl
  · have hyB : (relResKer D.p πZ K' (Z.basicOpen_le f) b y₀)
        ∈ relAltHB D.p πZ K' (Z.basicOpen f) b :=
      (Submodule.Quotient.mk_eq_zero _).mp hy
    rcases b with _ | b'
    · obtain ⟨M, hM⟩ := hCann 0 y₀.1 (congrArg Subtype.val ((Submodule.mem_bot R).mp hyB))
      exact ⟨M, (Submodule.Quotient.mk_eq_zero _).mpr
        ((Submodule.mem_bot R).mpr (Subtype.ext hM))⟩
    · obtain ⟨w, hw⟩ := hyB
      obtain ⟨N, w', hw'⟩ := hCsurj b' w
      obtain ⟨M, hM⟩ := hCann (b' + 1)
        ((f ^ N : Γ(Z, U.1)) • y₀.1 - relAltd D.p πZ K' U.1 b' w') (by
        rw [map_sub, hres_smul, ← LinearMap.comp_apply, hres_d, LinearMap.comp_apply, hw',
          relAltd_Γsmul,
          show resC (b' + 1) y₀.1
            = relAltd D.p πZ K' (Z.basicOpen f) b' w from hw.symm,
          sub_self])
      refine ⟨M + N, (Submodule.Quotient.mk_eq_zero _).mpr ⟨(f ^ M : Γ(Z, U.1)) • w', ?_⟩⟩
      refine (eq_comm.mpr (sub_eq_zero.mp ?_) :
        relAltd D.p πZ K' U.1 b' ((f ^ M : Γ(Z, U.1)) • w')
          = (f ^ (M + N) : Γ(Z, U.1)) • y₀.1)
      rw [relAltd_Γsmul D.p πZ K' U.1 b' _ w', pow_add, mul_smul, ← smul_sub]
      exact hM

end RelHPresheafChow

end AlgebraicGeometry.OModulePresheaf.Leray

private noncomputable local instance s5GradedAlgebra2 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
end
end OModulePresheaf_Leray_isQuasicoherent_relHPresheaf_chow
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_isQuasicoherent_relHPresheaf_chow
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

private noncomputable local instance s5GradedAlgebra2_r4 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
theorem AlgebraicGeometry.OModulePresheaf.Leray.isQuasicoherent_relHPresheaf_chow {R : Type
    u} [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN)
      b).IsQuasicoherent :=
  AlgebraicGeometry.OModulePresheaf.Leray.isQuasicoherent_relHPresheaf_chow' πZ D b
end

end Src_DotTwoNeronPort265

section Src_DotTwoNeronPort273

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_preimage_of_ih

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace Descend

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (i : Z ⟶ V)
  [IsClosedImmersion i]
variable (F : OModulePresheaf (i ≫ π))

theorem isCoherent_pushforward (hFc : F.IsCoherent) : (pushforward π i F).IsCoherent := fun U => by
  let : Module Γ(V, U.1) (F.obj (i ⁻¹ᵁ U.1)) := (pushforward π i F).moduleSections U.1
  let : Algebra Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) (F.obj (i ⁻¹ᵁ U.1)) :=
    ⟨fun a b x => by change ((i.appLE U.1 _ le_rfl).hom a * b) • x = _; rw [mul_smul]; rfl⟩
  have : Module.Finite Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => by
      obtain ⟨a, ha⟩ := i.app_surjective U.1 U.2 x
      refine ⟨a, ?_⟩
      change (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom a = x
      rw [Scheme.Hom.appLE_eq_app]
      exact ha
  have := hFc ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩
  exact Module.Finite.trans (R := Γ(V, U.1)) Γ(Z, i ⁻¹ᵁ U.1) (F.obj (i ⁻¹ᵁ U.1))

theorem isQuasicoherent_pushforward (hFq : F.IsQuasicoherent) : (pushforward π i
    F).IsQuasicoherent := fun U f => by
  let : Module Γ(V, U.1) (F.obj (i ⁻¹ᵁ U.1)) := (pushforward π i F).moduleSections U.1
  set g : Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom f with hg_def
  have hbo : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g := Scheme.preimage_basicOpen i f
  obtain ⟨hs, ha⟩ := hFq ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ g
  have hpow : ∀ n (y : F.obj (i ⁻¹ᵁ U.1)),
      (f ^ n : Γ(V, U.1)) • y = (g ^ n : Γ(Z, i ⁻¹ᵁ U.1)) • y := fun n y => by
    change (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom (f ^ n) • y = _
    rw [map_pow, Scheme.Hom.appLE_eq_app]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y, hny⟩ := hs (F.res hbo.ge (show F.obj (i ⁻¹ᵁ V.basicOpen f) from x))
    refine ⟨n, y, ?_⟩
    have key := congrArg (F.res hbo.le) hny
    rw [← LinearMap.comp_apply, ← F.res_comp, F.res_smul,
      ← LinearMap.comp_apply (g := F.res hbo.ge), ← F.res_comp,
      LinearMap.congr_fun (F.res_refl _) x] at key
    change F.res _ y = (i.appLE (V.basicOpen f) (i ⁻¹ᵁ V.basicOpen f) le_rfl).hom
        ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n))
      • (show F.obj (i ⁻¹ᵁ V.basicOpen f) from x)
    refine key.trans ?_
    congr 1
    rw [← CommRingCat.comp_apply (f := V.presheaf.map _), Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, map_pow, map_pow]
    congr 1
  · refine (ha y ?_).imp fun n hn => (hpow n y).trans hn
    refine (LinearMap.congr_fun (F.res_comp hbo.ge ((Opens.map i.base).monotone (V.basicOpen_le
      f))) y).trans ?_
    exact (congrArg (F.res hbo.ge)
      (show F.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y = 0 from hy)).trans (map_zero
        _)

theorem supportedIn_pushforward_image {Y' : Closeds Z} (hFs : F.SupportedIn Y') :
    (pushforward π i F).SupportedIn ⟨i.base '' Y', i.isClosedEmbedding.isClosedMap _ Y'.2⟩ := fun
      U hU =>
  hFs ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ (by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hxU, hxY'⟩ => ?_
    exact Set.eq_empty_iff_forall_notMem.mp hU (i.base x) ⟨hxU, ⟨x, hxY', rfl⟩⟩)

end AlgebraicGeometry.OModulePresheaf.Descend

end OModulePresheaf_cechFinite_preimage_of_ih
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_preimage_of_ih
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicGeometry.OModulePresheaf.Descend in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_preimage_of_ih
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)
    {Z₀ : TopologicalSpace.Closeds V}
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y'
      → G.CechFinite K)
    (F : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (Y' : TopologicalSpace.Closeds (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) (hY' : Y'
      < ⊤)
    (hFs : F.SupportedIn Y') :
    F.CechFinite (K.preimage (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι) := by
  have hrange : Set.range (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base = (Z₀ : Set V)
    :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal Z₀)
  let Y'' : Closeds V := ⟨(Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base '' Y',
    (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.isClosedEmbedding.isClosedMap _ Y'.2⟩
  have hY''_lt : Y'' < Z₀ := by
    refine lt_of_le_of_ne (fun v ⟨_, _, hvx⟩ => show v ∈ (Z₀ : Set V) from hvx ▸ hrange ▸
      Set.mem_range_self _)
      (fun heq => hY'.ne (SetLike.coe_injective (Set.eq_univ_of_forall fun x => ?_)))
    have hx : (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base x ∈ (Y'' : Set V) :=
      heq.symm ▸ (show (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base x ∈ (Z₀ : Set V)
        from hrange ▸ Set.mem_range_self x)
    obtain ⟨x', hx', hxx'⟩ := hx
    exact (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.isClosedEmbedding.injective hxx' ▸
      hx'
  exact (AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff
    (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι F K).mp
    (ih Y'' hY''_lt _ (isCoherent_pushforward π _ F hFc) (isQuasicoherent_pushforward π _ F hFq)
      (supportedIn_pushforward_image π _ F hFs))
end
end ProofImplementation

end Src_DotTwoNeronPort273

section Src_DotTwoNeronValuationTorsionTransferDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

noncomputable def integralClosureToPointValuation
    {R E Ω : Type u} [CommRing R] [Field E] [Field Ω]
    [Algebra R E] [Algebra R Ω] (V : ValuationSubring Ω) [Algebra R V]
    [IsScalarTower R V Ω] (a : E →ₐ[R] Ω) : integralClosure R E →ₐ[R] V := by
  let k := a.comp (integralClosure R E).val
  have hk (x : integralClosure R E) : k x ∈ V.toSubring := by
    have hx : IsIntegral R (k x) := IsIntegral.map a x.property
    have hx' : IsIntegral V (k x) := IsIntegral.tower_top hx
    obtain ⟨v, hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
    rw [← hv]
    exact v.property
  refine ⟨RingHom.codRestrict k.toRingHom V.toSubring hk, fun r => Subtype.ext ?_⟩
  change k (algebraMap R (integralClosure R E) r) =
    algebraMap V Ω (algebraMap R V r)
  rw [k.commutes, ← IsScalarTower.algebraMap_apply R V Ω]

theorem integralClosureToPointValuation_comp
    {R E Ω : Type u} [CommRing R] [Field E] [Field Ω]
    [Algebra R E] [Algebra R Ω] (V : ValuationSubring Ω) [Algebra R V]
    [IsScalarTower R V Ω] (a : E →ₐ[R] Ω) :
    (algebraMap V Ω).comp (integralClosureToPointValuation V a).toRingHom =
      a.toRingHom.comp (algebraMap (integralClosure R E) E) :=
  RingHom.ext fun _ => rfl

theorem relative_torsion_of_separated_valuation_generic_torsion
    {R V Ω : Type u} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V]
    [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (L : RelativeGroupLaw R f) (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap V Ω))
    L.IsTorsionPoint (j ≫ t) n (GoodReductionJacobian.schemeHomOverComp j rfl x) →
      L.IsTorsionPoint t n x := by
  intro j hx
  change L.nsmul t n x = L.one t
  apply relative_valuation_generic_restriction_injective (Ω := Ω) t
  change GoodReductionJacobian.schemeHomOverComp j rfl (L.nsmul t n x) =
    GoodReductionJacobian.schemeHomOverComp j rfl (L.one t)
  rw [L.nsmul_natural t (j ≫ t) j rfl n x, L.one_natural t (j ≫ t) j rfl]
  exact hx

theorem neron_point_valuation_torsion_lift_of_unramified_field
    {R K E Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra.FormallyUnramified R (integralClosure R E)]
    [Field Ω] [Algebra R Ω] (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
    (a : E →ₐ[R] Ω)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (L : RelativeGroupLaw R f) (hN : NeronUniqueExtension R K f) (n : ℕ)
    (z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R E))) f) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap V Ω))
    let t := Spec.map (CommRingCat.ofHom (algebraMap R V))
    ∀ (y : SchemeHomOver (j ≫ t) f), L.IsTorsionPoint (j ≫ t) n y →
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ z.1 = y.1 →
      ∃ x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ j ≫ x.1 = y.1 := by
  intro j t y hy hzy
  let W := integralClosure R E
  let tW := Spec.map (CommRingCat.ofHom (algebraMap R W))
  let c := integralClosureToPointValuation V a
  let q := Spec.map (CommRingCat.ofHom c.toRingHom)
  have hq : q ≫ tW = t := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : R →+* V => Spec.map (CommRingCat.ofHom g))
      (RingHom.ext fun r => c.commutes r)
  have hjq : j ≫ q =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap W E)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, integralClosureToPointValuation_comp]
  obtain ⟨w, hw⟩ := neron_point_extends_over_unramified_integralClosure hN z
  let x := GoodReductionJacobian.schemeHomOverComp q hq w
  have hx : j ≫ x.1 = y.1 := by
    change j ≫ (q ≫ w.1) = y.1
    rw [← Category.assoc, hjq, Category.assoc, hw, hzy]
  have hxy : GoodReductionJacobian.schemeHomOverComp j rfl x = y := Subtype.ext hx
  have ht : L.IsTorsionPoint (j ≫ t) n
      (GoodReductionJacobian.schemeHomOverComp j rfl x) := by
    simpa only [hxy] using hy
  exact ⟨x, relative_torsion_of_separated_valuation_generic_torsion L t n x ht, hx⟩

end DotTwoMerel

end Src_DotTwoNeronValuationTorsionTransferDraft

section Src_DotTwoPrimeToResidue

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u

theorem natCast_isUnit_of_coprime_residue_char
    {R : Type u} [CommRing R] [IsLocalRing R]
    (p n : ℕ) (hp : p.Prime) [CharP (IsLocalRing.ResidueField R) p]
    (hn : Nat.Coprime n p) : IsUnit (n : R) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  intro hz
  have hd := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p n).mp hz
  exact hp.not_dvd_one (by simpa only [hn.gcd_eq_one] using Nat.dvd_gcd hd (dvd_refl p))

end DotTwoMerel

end Src_DotTwoPrimeToResidue

section Src_DotTwoTamePort035

noncomputable section

universe u v

open CategoryTheory Limits

namespace Algebra

end Algebra

namespace RingHom

def FiniteEtale {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.FiniteEtale R S

lemma finiteEtale_algebraMap_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).FiniteEtale ↔ Algebra.FiniteEtale R S := by
  simp only [RingHom.FiniteEtale]
  congr!
  exact Algebra.algebra_ext _ _ fun _ ↦ rfl

namespace FiniteEtale

lemma iff_finite_and_etale
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    f.FiniteEtale ↔ f.Etale ∧ f.Finite := by
  rw [FiniteEtale, Finite, Etale]
  rw [Algebra.finiteEtale_iff]

lemma eq_and :
    @FiniteEtale.{u, v} =
      (fun R S (_ : CommRing R) (_ : CommRing S) f ↦ f.Etale ∧ f.Finite) := by
  ext
  rw [iff_finite_and_etale]

lemma isStableUnderBaseChange : IsStableUnderBaseChange FiniteEtale := by
  rw [eq_and]
  exact Etale.isStableUnderBaseChange.and finite_isStableUnderBaseChange

lemma respectsIso : RespectsIso FiniteEtale := by
  rw [eq_and]
  apply Etale.respectsIso.and finite_respectsIso

lemma hasFiniteProducts : HasFiniteProducts FiniteEtale := by
  introv R _ hf
  simp_rw [finiteEtale_algebraMap_iff] at hf ⊢
  constructor

lemma hasEqualizers : HasEqualizers FiniteEtale := by
  introv R hS hT
  rw [finiteEtale_algebraMap_iff] at hS hT ⊢
  apply Algebra.Etale.equalizer

lemma hasStableEqualizers : HasStableEqualizers FiniteEtale := by
  introv R hA hB
  rw [finiteEtale_algebraMap_iff] at hA hB
  exact Algebra.tensorEqualizer_bijective_of_finite_of_etale f g

instance : (toMorphismProperty RingHom.FiniteEtale).IsStableUnderCobaseChange := by
  rw [isStableUnderCobaseChange_toMorphismProperty_iff]
  exact isStableUnderBaseChange

end FiniteEtale

end RingHom

namespace AlgebraicGeometry

class IsFiniteEtale {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop
  extends IsFinite f, Etale f

theorem isFiniteEtale_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsFiniteEtale f ↔ IsFinite f ∧ Etale f :=
  ⟨fun h => ⟨h.toIsFinite, h.toEtale⟩, fun h => { toIsFinite := h.1, toEtale := h.2 }⟩

namespace IsFiniteEtale

open MorphismProperty

lemma eq_inf :
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) =
      (show MorphismProperty Scheme.{u} from
        (@IsFinite : MorphismProperty Scheme.{u}) ⊓
          (@Etale : MorphismProperty Scheme.{u})) := by
  ext f
  rw [isFiniteEtale_iff]
  rfl

instance : ContainsIdentities
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) where
  id_mem X := @IsFiniteEtale.mk _ _ _
    (by infer_instance) (by infer_instance)

instance : IsStableUnderComposition
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : IsFinite f := hf.toIsFinite
    let _ : IsFinite g := hg.toIsFinite
    let _ : Etale f := hf.toEtale
    let _ : Etale g := hg.toEtale
    exact @IsFiniteEtale.mk _ _ _ inferInstance inferInstance

instance : IsMultiplicative
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) where

instance : IsStableUnderBaseChange
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) where
  of_isPullback h hg := @IsFiniteEtale.mk _ _ _
    (MorphismProperty.of_isPullback
      (P := (@IsFinite : MorphismProperty Scheme.{u})) h hg.toIsFinite)
    (MorphismProperty.of_isPullback
      (P := (@Etale : MorphismProperty Scheme.{u})) h hg.toEtale)

instance : HasOfPostcompProperty
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) where
  of_postcomp f g hg hfg := @IsFiniteEtale.mk _ _ _
    (MorphismProperty.of_postcomp
      (@IsFinite : MorphismProperty Scheme.{u}) f g hg.toIsFinite hfg.toIsFinite)
    (MorphismProperty.of_postcomp
      (@Etale : MorphismProperty Scheme.{u}) f g hg.toEtale hfg.toEtale)

instance : HasAffineProperty
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (affineAnd RingHom.FiniteEtale) := by
  let hFiniteAffine : HasAffineProperty
      (@IsFinite : MorphismProperty Scheme.{u})
      (affineAnd RingHom.Finite) := by
    rw [HasAffineProperty.affineAnd_iff
      (@IsFinite : MorphismProperty Scheme.{u})
      RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away
      RingHom.finite_ofLocalizationSpan]
    intro X Y f
    exact isFinite_iff f
  let hEtaleRing : HasRingHomProperty
      (@Etale : MorphismProperty Scheme.{u}) RingHom.Etale :=
    { isLocal_ringHomProperty := RingHom.Etale.propertyIsLocal
      eq_affineLocally' := by
        ext X Y f
        rw [etale_iff, affineLocally_iff_forall_isAffineOpen] }
  let _ : HasAffineProperty
      (@IsFinite : MorphismProperty Scheme.{u})
      (affineAnd RingHom.Finite) := hFiniteAffine
  let _ : HasRingHomProperty
      (@Etale : MorphismProperty Scheme.{u}) RingHom.Etale := hEtaleRing
  have hFiniteLocal : IsZariskiLocalAtTarget
      (@IsFinite : MorphismProperty Scheme.{u}) :=
    (HasAffineProperty.iff
      (P := (@IsFinite : MorphismProperty Scheme.{u}))
      (Q := affineAnd RingHom.Finite)).mp hFiniteAffine |>.1
  have hEtaleAffine : HasAffineProperty
      (@Etale : MorphismProperty Scheme.{u})
      (sourceAffineLocally RingHom.Etale) :=
    { isLocal_affineProperty := sourceAffineLocally_isLocal _
        hEtaleRing.isLocal_ringHomProperty.respectsIso
        hEtaleRing.isLocal_ringHomProperty.localizationAwayPreserves
        hEtaleRing.isLocal_ringHomProperty.ofLocalizationSpan
      eq_targetAffineLocally' := hEtaleRing.eq_affineLocally' }
  have hEtaleLocal : IsZariskiLocalAtTarget
      (@Etale : MorphismProperty Scheme.{u}) :=
    (HasAffineProperty.iff
      (P := (@Etale : MorphismProperty Scheme.{u}))
      (Q := sourceAffineLocally RingHom.Etale)).mp hEtaleAffine |>.1
  have hInfLocal : IsZariskiLocalAtTarget
      (show MorphismProperty Scheme.{u} from
        (@IsFinite : MorphismProperty Scheme.{u}) ⊓
          (@Etale : MorphismProperty Scheme.{u})) :=
    @MorphismProperty.IsLocalAtTarget.inf _ _ _
      (@IsFinite : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) hFiniteLocal hEtaleLocal
  have hEq : affineAnd RingHom.FiniteEtale =
      AffineTargetMorphismProperty.of
        (show MorphismProperty Scheme.{u} from
          (@IsFinite : MorphismProperty Scheme.{u}) ⊓
            (@Etale : MorphismProperty Scheme.{u})) := by
    ext X Y f _
    change affineAnd RingHom.FiniteEtale f ↔ IsFinite f ∧ Etale f
    rw [affineAnd_apply, RingHom.FiniteEtale.iff_finite_and_etale]
    constructor
    · rintro ⟨hX, hEtale, hFinite⟩
      let _ : IsAffine X := hX
      exact ⟨
        (HasAffineProperty.iff_of_isAffine
          (P := (@IsFinite : MorphismProperty Scheme.{u}))
          (Q := affineAnd RingHom.Finite) (f := f)).mpr ⟨hX, hFinite⟩,
        (HasRingHomProperty.iff_of_isAffine
          (P := (@Etale : MorphismProperty Scheme.{u}))
          (Q := RingHom.Etale) (f := f)).mpr hEtale⟩
    · rintro ⟨hFinite, hEtale⟩
      have hAffineFinite : affineAnd RingHom.Finite f :=
        (HasAffineProperty.iff_of_isAffine
          (P := (@IsFinite : MorphismProperty Scheme.{u}))
          (Q := affineAnd RingHom.Finite) (f := f)).mp hFinite
      obtain ⟨hX, hFinite⟩ := hAffineFinite
      let _ : IsAffine X := hX
      have hEtale' : RingHom.Etale (f.appTop).hom :=
        (HasRingHomProperty.iff_of_isAffine
          (P := (@Etale : MorphismProperty Scheme.{u}))
          (Q := RingHom.Etale) (f := f)).mp hEtale
      exact ⟨hX, hEtale', hFinite⟩
  have hInfHAP : HasAffineProperty
      (show MorphismProperty Scheme.{u} from
        (@IsFinite : MorphismProperty Scheme.{u}) ⊓
          (@Etale : MorphismProperty Scheme.{u}))
      (affineAnd RingHom.FiniteEtale) :=
    (HasAffineProperty.iff
      (P := (show MorphismProperty Scheme.{u} from
        (@IsFinite : MorphismProperty Scheme.{u}) ⊓
          (@Etale : MorphismProperty Scheme.{u})))
      (Q := affineAnd RingHom.FiniteEtale)).mpr ⟨hInfLocal, hEq⟩
  exact eq_inf.symm ▸ hInfHAP

instance {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsFiniteEtale f] [IsFiniteEtale g] :
    IsFiniteEtale (f ≫ g) where

lemma mono_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFiniteEtale f] :
    Mono f ↔ IsOpenImmersion f ∧ IsClosedImmersion f := by
  refine ⟨fun hf ↦ ⟨inferInstance, ?_⟩, fun ⟨hfo, _⟩ ↦ inferInstance⟩
  · rw [IsClosedImmersion.iff_isFinite_and_mono]
    exact ⟨inferInstance, inferInstance⟩

end IsFiniteEtale

def FiniteEtale (X : Scheme.{u}) : Type _ :=
  MorphismProperty.Over
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) X

namespace FiniteEtale

variable (X : Scheme.{u})

instance : Category (FiniteEtale X) := by
  unfold FiniteEtale
  exact MorphismProperty.Comma.instCategory
    (Functor.id Scheme) (Functor.fromPUnit X)
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤ ⊤

abbrev finiteEtaleOverCategory (X : Scheme.{u}) :
    Category (MorphismProperty.Over
      (@IsFiniteEtale : MorphismProperty Scheme.{u})
      (⊤ : MorphismProperty Scheme.{u}) X) :=
  instCategory X

private local instance s5FinEtOverCat (X : Scheme.{u}) :
    Category (MorphismProperty.Over
      (@IsFiniteEtale : MorphismProperty Scheme.{u})
      (⊤ : MorphismProperty Scheme.{u}) X) :=
  finiteEtaleOverCategory X

theorem finiteEtaleHasPullbacksAlong
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  ⟨fun _ _ ↦ inferInstance⟩

theorem finiteEtaleIsStableUnderBaseChangeAlong
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  ⟨fun h hf ↦ MorphismProperty.of_isPullback
    (P := (@IsFiniteEtale : MorphismProperty Scheme.{u})) h hf⟩

private local instance s5FinEtHasPb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  finiteEtaleHasPullbacksAlong f

private local instance s5FinEtStable {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  finiteEtaleIsStableUnderBaseChangeAlong f

def forget : FiniteEtale X ⥤ Over X :=
  MorphismProperty.Over.forget
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) X

def forgetFullyFaithful : (FiniteEtale.forget X).FullyFaithful :=
  MorphismProperty.Comma.forgetFullyFaithful
    (Functor.id Scheme) (Functor.fromPUnit X)
    (@IsFiniteEtale : MorphismProperty Scheme.{u})

instance : (FiniteEtale.forget X).Full :=
  (forgetFullyFaithful X).full
instance : (FiniteEtale.forget X).Faithful :=
  (forgetFullyFaithful X).faithful

instance : HasTerminal (FiniteEtale X) :=
  (MorphismProperty.Over.mkIdTerminal
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) X).hasTerminal

instance : HasPullbacks (FiniteEtale X) :=
  MorphismProperty.Over.hasPullbacks
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) X

instance (f : FiniteEtale X) : IsFiniteEtale f.hom := f.2

def toAffine : FiniteEtale X ⥤ Affine X where
  obj f := ⟨f.toComma, inferInstance⟩
  map {X Y} f := ⟨f.toCommaMorphism, trivial, trivial⟩

def toAffineFullyFaithful : (toAffine X).FullyFaithful where
  preimage f := ⟨f.toCommaMorphism, trivial, trivial⟩

instance : (toAffine X).Faithful := (toAffineFullyFaithful X).faithful
instance : (toAffine X).Full := (toAffineFullyFaithful X).full

instance : HasFiniteColimits (FiniteEtale X) :=
  AffineAnd.hasFiniteColimits
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    RingHom.FiniteEtale.respectsIso
    RingHom.FiniteEtale.hasFiniteProducts
    RingHom.FiniteEtale.hasEqualizers

instance (f g : FiniteEtale X) (i : f ⟶ g) : IsFiniteEtale i.hom.left := by
  apply MorphismProperty.of_postcomp
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (W' := (@IsFiniteEtale : MorphismProperty Scheme.{u})) _ g.hom
  · exact g.2
  · rw [MorphismProperty.Over.w i]
    exact f.2

lemma mono_iff (f g : FiniteEtale X) (i : f ⟶ g) :
    Mono i ↔ IsOpenImmersion i.hom.left ∧ IsClosedImmersion i.hom.left := by
  rw [← IsFiniteEtale.mono_iff]
  let G : FiniteEtale X ⥤ Over X := FiniteEtale.forget X
  let _ : CreatesLimitsOfShape WalkingCospan G := by
    dsimp only [G, FiniteEtale.forget]
    exact MorphismProperty.Over.createsLimitsOfShape_walkingCospan
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) X
  have : PreservesLimitsOfShape WalkingCospan G := by
    infer_instance
  let F : FiniteEtale X ⥤ Scheme.{u} :=
    G ⋙ Over.forget X
  have : PreservesLimitsOfShape WalkingCospan F := inferInstance
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · change Mono (F.map i)
    exact @Functor.map_mono _ _ _ _ F inferInstance _ _ i hi
  · apply F.mono_of_mono_map (f := i)
    change Mono i.hom.left
    exact hi

variable {X}

abbrev pullback {Y : Scheme.{u}} (f : X ⟶ Y) : FiniteEtale Y ⥤ FiniteEtale X :=
  MorphismProperty.Over.pullback
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) f

def mk {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : FiniteEtale X :=
  MorphismProperty.Over.mk
    (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
    (⊤ : MorphismProperty Scheme.{u}) f inferInstance

@[simp]
lemma mk_hom {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : (mk f).hom = f := rfl

@[simp]
lemma mk_left {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : (mk f).left = T := rfl

open RingHom in
instance {Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (pullback f) := by
  have (R S : CommRingCat.{u}) (f : R ⟶ S) :
      PreservesFiniteLimits (MorphismProperty.Under.pushout
        (RingHom.toMorphismProperty RingHom.FiniteEtale) ⊤ f) := by
    exact FiniteEtale.hasStableEqualizers.preservesFiniteLimits_pushout
      FiniteEtale.respectsIso FiniteEtale.hasFiniteProducts FiniteEtale.hasEqualizers f
  change PreservesFiniteColimits (MorphismProperty.Over.pullback
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) f)
  exact AffineAnd.preservesFiniteColimits_pullback
    (X := X) (Y := Y)
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    FiniteEtale.respectsIso
    FiniteEtale.hasFiniteProducts
    FiniteEtale.hasEqualizers f

end FiniteEtale

end AlgebraicGeometry

end

end Src_DotTwoTamePort035

section Src_DotTwoTamePort068

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_infiniteG_coeff_adicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (IsLocalRing.maximalIdeal R)
      (fun N : ℕ =>
        (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (IsLocalRing.maximalIdeal R)
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_infiniteGIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd hMN i)
    i

theorem henselFactorization_exists_infiniteG_limitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G : R[X], G.natDegree ≤ m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - G).coeff i ∈
          IsLocalRing.maximalIdeal R ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (IsLocalRing.maximalIdeal R)
      (N := m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteGIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteG_coeff_adicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteH_coeff_adicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (IsLocalRing.maximalIdeal R)
      (fun N : ℕ =>
        (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (IsLocalRing.maximalIdeal R)
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_infiniteHIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd hMN i)
    i

theorem henselFactorization_exists_infiniteH_limitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ H : R[X], H.natDegree ≤ d - m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - H).coeff i ∈
          IsLocalRing.maximalIdeal R ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (IsLocalRing.maximalIdeal R)
      (N := d - m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteHIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteH_coeff_adicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_exists_limit_factorization_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_infiniteG_limitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd with
    ⟨G, hGdeg, hGlim⟩
  rcases henselFactorization_exists_infiniteH_limitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd with
    ⟨H, hHdeg, hHlim⟩
  have hfactor : f = G * H := by
    apply henselFactorization_limit_factor_eq_of_approximants
      (I := IsLocalRing.maximalIdeal R)
      (Gseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (Hseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
    · intro n i
      exact (Ideal.pow_le_pow_right (Nat.le_succ n))
        (henselFactorization_infiniteCorr_error_coeff_mem_maximalIdeal_pow_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd n i)
    · exact hGlim
    · exact hHlim
  have hGred : ∀ i : ℕ, (G - g0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := IsLocalRing.maximalIdeal R)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (P := G) (P0 := g0) hGlim
      (henselFactorization_infiniteGIter_reduction_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
  have hHred : ∀ i : ℕ, (H - h0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := IsLocalRing.maximalIdeal R)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
          n)
      (P := H) (P0 := h0) hHlim
      (henselFactorization_infiniteHIter_reduction_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hfactor0 hbezFactor hmd)
  have hGmap0 :
      G.map (IsLocalRing.residue R) =
        g0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hGred
  have hHmap0 :
      H.map (IsLocalRing.residue R) =
        h0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hHred
  refine ⟨G, H, hGdeg, hHdeg, hfactor, ?_, ?_⟩
  · rw [hGmap0, hg0map]
  · rw [hHmap0, hh0map]

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort068

section Src_DotTwoTamePort069

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_infiniteG_coeff_spanAdicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (Ideal.span ({π} : Set R))
      (fun N : ℕ =>
        (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (Ideal.span ({π} : Set R))
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
        (π := π) g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        hMN i)
    i

theorem henselFactorization_exists_infiniteG_spanLimitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G : R[X], G.natDegree ≤ m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - G).coeff i ∈
          Ideal.span ({π} : Set R) ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (Ideal.span ({π} : Set R))
      (N := m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteGIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteG_coeff_spanAdicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteH_coeff_spanAdicCoeffCauchy_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (i : ℕ) :
    henselFactorization_adicCoeffCauchy (Ideal.span ({π} : Set R))
      (fun N : ℕ =>
        (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N).coeff i) := by
  exact henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    (Ideal.span ({π} : Set R))
    (Pseq := fun N : ℕ =>
      henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N)
    (by
      intro M N hMN i
      exact henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
        (π := π) h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        hMN i)
    i

theorem henselFactorization_exists_infiniteH_spanLimitPolynomial_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ H : R[X], H.natDegree ≤ d - m ∧
      ∀ n i : ℕ,
        (henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) n - H).coeff i ∈
          Ideal.span ({π} : Set R) ^ n := by
  exact
    henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
      (Ideal.span ({π} : Set R))
      (N := d - m)
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (henselFactorization_infiniteHIter_natDegree_le_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd)
      (fun i =>
        henselFactorization_infiniteH_coeff_spanAdicCoeffCauchy_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd i)

theorem henselFactorization_infiniteCorr_error_coeff_mem_span_pow_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (f - henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N *
          henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N).coeff i ∈
        Ideal.span ({π} : Set R) ^ (N + 1) := by
  intro N i
  rcases henselFactorization_infiniteCorr_factor_prefix_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N with
    ⟨fN, hfactor⟩
  exact henselFactorization_coeff_mem_span_pow_of_factor
    (π := π) (n := N + 1) hfactor i

theorem henselFactorization_exists_limit_factorization_of_mem_span_principal
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} [IsPrecomplete (Ideal.span ({π} : Set R)) R]
    [IsHausdorff (Ideal.span ({π} : Set R)) R]
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_infiniteG_spanLimitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd with
    ⟨G, hGdeg, hGlim⟩
  rcases henselFactorization_exists_infiniteH_spanLimitPolynomial_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd with
    ⟨H, hHdeg, hHlim⟩
  let I : Ideal R := Ideal.span ({π} : Set R)
  have hfactor : f = G * H := by
    apply henselFactorization_limit_factor_eq_of_approximants
      (I := I)
      (Gseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (Hseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
    · intro n i
      exact (Ideal.pow_le_pow_right (Nat.le_succ n))
        (by
          simpa [I] using
            henselFactorization_infiniteCorr_error_coeff_mem_span_pow_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd n i)
    · simpa [I] using hGlim
    · simpa [I] using hHlim
  have hGredSpan : ∀ i : ℕ, (G - g0).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := Ideal.span ({π} : Set R))
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (P := G) (P0 := g0) hGlim
      (henselFactorization_henselIterate_span_singleton g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd))
  have hHredSpan : ∀ i : ℕ, (H - h0).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_limit_reduction_of_approx_reduction
      (I := Ideal.span ({π} : Set R))
      (Pseq := fun n : ℕ =>
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          n)
      (P := H) (P0 := h0) hHlim
      (henselFactorization_henselIterate_span_singleton h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd))
  have hspan_le :
      Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπmem
  have hGred : ∀ i : ℕ, (G - g0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    fun i => hspan_le (hGredSpan i)
  have hHred : ∀ i : ℕ, (H - h0).coeff i ∈ IsLocalRing.maximalIdeal R :=
    fun i => hspan_le (hHredSpan i)
  have hGmap0 :
      G.map (IsLocalRing.residue R) =
        g0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hGred
  have hHmap0 :
      H.map (IsLocalRing.residue R) =
        h0.map (IsLocalRing.residue R) :=
    henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal hHred
  refine ⟨G, H, hGdeg, hHdeg, hfactor, ?_, ?_⟩
  · rw [hGmap0, hg0map]
  · rw [hHmap0, hh0map]

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort069

section Src_DotTwoValuativeScaling

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open PowerSeries

namespace DotTwoMerel
universe u
noncomputable section

theorem proper_baseRestriction_bijective
    {k R K : Type u} [CommRing k] [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) :
    let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
    Function.Bijective (GoodReductionJacobian.schemeHomOverComp
      (t := t) (t' := q ≫ t) q rfl (f := f)) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
  constructor
  · intro x y h
    apply Subtype.ext
    have hxy : q ≫ x.1 = q ≫ y.1 := congrArg Subtype.val h
    obtain ⟨z, _, hz⟩ := proper_existsUnique_extension f (q ≫ x.1) t
      (by rw [Category.assoc, x.2])
    exact (hz x.1 ⟨rfl, x.2⟩).trans (hz y.1 ⟨hxy.symm, y.2⟩).symm
  · intro x
    obtain ⟨y, hy, _⟩ := proper_existsUnique_extension f x.1 t x.2
    exact ⟨⟨y, hy.2⟩, Subtype.ext hy.1⟩

def proper_basePointEquiv
    {k R K : Type u} [CommRing k] [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (G : RelativeGroupLaw k f)
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) :
    let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let _ := G.pointGroup t
    let _ := G.pointGroup (q ≫ t)
    SchemeHomOver t f ≃* SchemeHomOver (q ≫ t) f := by
  intro q gi gg
  exact MulEquiv.ofBijective (pointRestrictionHom G t (q ≫ t) q rfl)
    (proper_baseRestriction_bijective f t)

theorem proper_point_eq_one_of_valuative_scaling
    {k R K : Type u} [CommRing k] [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (G : RelativeGroupLaw k f)
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hrt : r ≫ t = 𝟙 _)
    (s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R))
    (hs : s ≫ t = t) (hrs : r ≫ s = r)
    (v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    (hv : let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
      v ≫ q = q ≫ s)
    (c : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (x : let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
      SchemeHomOver (q ≫ t) f)
    (hscale : let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let _ := G.pointGroup (q ≫ t)
      (GoodReductionJacobian.schemeHomOverComp (q ≫ t) (Category.comp_id _) c) * x =
        GoodReductionJacobian.schemeHomOverComp v
          (by rw [← Category.assoc, hv, Category.assoc, hs]) x) :
    c = G.one (𝟙 _) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let _ := G.pointGroup t
  let _ := G.pointGroup (q ≫ t)
  let _ := G.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let e := proper_basePointEquiv (K := K) G t
  let y := e.symm x
  let z := GoodReductionJacobian.schemeHomOverComp t (Category.comp_id _) c
  let sy := GoodReductionJacobian.schemeHomOverComp s hs y
  have h_e (w : SchemeHomOver t f) : (e w).1 = q ≫ w.1 := rfl
  have hy : e y = x := e.apply_symm_apply x
  have hz : e z = GoodReductionJacobian.schemeHomOverComp (q ≫ t) (Category.comp_id _) c := by
    apply Subtype.ext
    change q ≫ (t ≫ c.1) = (q ≫ t) ≫ c.1
    exact (Category.assoc q t c.1).symm
  have hsy : e sy = GoodReductionJacobian.schemeHomOverComp v
      (by rw [← Category.assoc, hv, Category.assoc, hs]) x := by
    apply Subtype.ext
    change q ≫ (s ≫ y.1) = v ≫ x.1
    rw [← Category.assoc, ← hv, Category.assoc, ← h_e y, hy]
  have hzy : z * y = sy := by
    apply e.injective
    rw [map_mul, hz, hy, hsy]
    exact hscale
  let red := pointRestrictionHom G t (𝟙 (Spec (CommRingCat.of k))) r hrt
  have hrz : red z = c := by
    apply Subtype.ext
    change r ≫ (t ≫ c.1) = c.1
    rw [← Category.assoc, hrt, Category.id_comp]
  have hrsy : red sy = red y := by
    apply Subtype.ext
    change r ≫ (s ≫ y.1) = r ≫ y.1
    rw [← Category.assoc, hrs]
  have hred : red (z * y) = red sy := congrArg (fun z' => red z') hzy
  rw [map_mul, hrz, hrsy] at hred
  suffices c = 1 by exact this
  exact mul_right_cancel (hred.trans (one_mul _).symm)

end
end DotTwoMerel

end Src_DotTwoValuativeScaling
