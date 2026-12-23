import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Valuation.Integral
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M079
import Conjectures.Erdos.MerelMaximalWeil.M084
import Conjectures.Erdos.MerelMaximalWeil.M086
import Conjectures.Erdos.MerelMaximalWeil.M087
import Conjectures.Erdos.MerelMaximalWeil.M093
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M103
import Conjectures.Erdos.MerelMaximalWeil.M104
import Conjectures.Erdos.MerelMaximalWeil.M105
import Conjectures.Erdos.MerelMaximalWeil.M108

section Src_DotTwoAlpogeValuedInertiaDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing IsDedekindDomain
open RamificationTheory.HilbertRamification.ValuationSubring
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped NumberField WithZero CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section

theorem alpoge_valued_inertia_fixes_native_torsion
    {L F Ω : Type} [Field L] [NumberField L] [Field F] [Field Ω]
    {A : Grp (Over (Spec (.of L)))} (M : AbelianBadPlaces.GoodModelGeneric L A)
    (embed : L →+* F) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (iV : 𝓞 L →+* v.valuationSubring)
    (hiV : ∀ z : 𝓞 L, algebraMap v.valuationSubring F (iV z) = embed (z : L))
    (ha : IsUnit (iV M.a))
    [Algebra F Ω] [IsGalois F Ω]
    {Θ : Type*} [LinearOrderedCommGroupWithZero Θ]
    (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (g : Ω ≃ₐ[F] Ω) (hg : henselianResidueAction v w g = 1)
    (n : ℕ) (hn : IsUnit (n : v.valuationSubring))
    (x : Over.mk (Spec.map (CommRingCat.ofHom
      ((algebraMap F Ω).comp embed))) ⟶ A.X)
    (hx : x ^ n = 1) :
    ∃ hs : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap F Ω).comp embed)) =
      Spec.map (CommRingCat.ofHom ((algebraMap F Ω).comp embed)),
      Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) hs ≫ x = x := by
  let O := w.valuationSubring
  let κΩ : L →+* Ω := (algebraMap F Ω).comp embed
  let τ : O →+* O := henselianValuationActionHom v w g
  let iO : 𝓞 L →+* O := (algebraMap v.valuationSubring O).comp iV
  let φ : Localization.Away M.a →+* O :=
    IsLocalization.Away.lift (g := iO) M.a (ha.map (algebraMap v.valuationSubring O))
  have hφ (a : 𝓞 L) : φ (algebraMap (𝓞 L) (Localization.Away M.a) a) = iO a :=
    IsLocalization.lift_eq _ a
  have hκ : (algebraMap O Ω).comp φ = κΩ.comp M.κ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers M.a)
    ext a
    simp only [RingHom.comp_apply]
    rw [hφ, M.hι]
    change algebraMap O Ω (algebraMap v.valuationSubring O
      (iV a)) = algebraMap F Ω (embed (a : L))
    rw [← IsScalarTower.algebraMap_apply v.valuationSubring O Ω,
      IsScalarTower.algebraMap_apply v.valuationSubring F Ω, hiV]
  have hσK : g.toRingHom.comp κΩ = κΩ := RingHom.ext fun a =>
    g.commutes (embed a)
  have hσO : (algebraMap O Ω).comp τ = g.toRingHom.comp (algebraMap O Ω) :=
    RingHom.ext fun _ => rfl
  have hτφ : τ.comp φ = φ := by
    apply RingHom.ext
    intro a
    apply IsFractionRing.injective O Ω
    change ((algebraMap O Ω).comp τ) (φ a) = (algebraMap O Ω).comp φ a
    calc
      _ = g (((algebraMap O Ω).comp φ) a) := by rw [hσO]; rfl
      _ = _ := by rw [hκ]; exact DFunLike.congr_fun hσK (M.κ a)
  have hs : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom κΩ) =
      Spec.map (CommRingCat.ofHom κΩ) := by
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hσK]
  have hres (a : O) : τ a - a ∈ maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    change residue O ((henselianGalToDecomposition v w g) • a) = residue O a
    rw [← henselianResidueAction_residue, hg]
    rfl
  exact ⟨hs, alpoge_goodModel_fixes_torsion M O κΩ φ hκ τ g.toRingHom hτφ hσO hs hres n
    (by simpa only [map_natCast] using hn.map (algebraMap v.valuationSubring O)) x hx⟩

end
end DotTwoMerel

end Src_DotTwoAlpogeValuedInertiaDraft

section Src_DotTwoHenselianActualTestActionsDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u

section Actions

variable {K Ω : Type u} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
variable (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
variable (F : Ω ≃ₐ[K] Ω)


noncomputable def henselianValuationTestAction : RelativeTestPoints L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) →+ RelativeTestPoints L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) :=
  relativeTestRestriction L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) (Spec.algebraMap v.valuationSubring w.valuationSubring) (Spec.map (CommRingCat.ofHom (henselianValuationActionHom v w F)))
    (henselianValuationAction_over_base v w F)

noncomputable def henselianGenericTestAction :
    RelativeTestPoints L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) →+ RelativeTestPoints L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) :=
  relativeTestRestriction L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.map (CommRingCat.ofHom F.toRingHom)) (by
    rw [← Category.assoc, henselianValuationAction_generic_square v w F, Category.assoc,
      henselianValuationAction_over_base v w F])

noncomputable def henselianResidueTestAction :
    RelativeTestPoints L hc ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) →+ RelativeTestPoints L hc ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) :=
  relativeTestRestriction L hc ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring))
    (Spec.map (CommRingCat.ofHom (henselianResidueAction v w F).toRingHom)) (by
      rw [← Category.assoc, henselianValuationAction_residue_square v w F, Category.assoc,
        henselianValuationAction_over_base v w F])

theorem henselianGenericTestAction_square :
    (relativeTestRestriction L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.algebraMap w.valuationSubring Ω) rfl).comp (henselianValuationTestAction v w L hc F) =
      (henselianGenericTestAction v w L hc F).comp (relativeTestRestriction L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.algebraMap w.valuationSubring Ω) rfl) :=
  relativeTestRestriction_commute L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.algebraMap w.valuationSubring Ω) rfl _ _ _ _
    (henselianValuationAction_generic_square v w F)

theorem henselianResidueTestAction_square :
    (relativeTestRestriction L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) rfl).comp (henselianValuationTestAction v w L hc F) =
      (henselianResidueTestAction v w L hc F).comp (relativeTestRestriction L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) rfl) :=
  relativeTestRestriction_commute L hc (Spec.algebraMap v.valuationSubring w.valuationSubring) ((Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (Spec.map (CommRingCat.ofHom (residue w.valuationSubring))) rfl _ _ _ _
    (henselianValuationAction_residue_square v w F)

theorem henselianResidueTestAction_eq_id_of_mem_inertia
    (hF : henselianResidueAction v w F = 1) :
    henselianResidueTestAction v w L hc F = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  change relativeTestToPoint (henselianResidueTestAction v w L hc F x) = relativeTestToPoint x
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (henselianResidueAction v w F).toRingHom) ≫
    (relativeTestToPoint x).1 = (relativeTestToPoint x).1
  rw [hF, show (1 : ResidueField w.valuationSubring ≃ₐ[ResidueField v.valuationSubring]
    ResidueField w.valuationSubring).toRingHom = RingHom.id _ from rfl, CommRingCat.ofHom_id]
  erw [Spec.map_id]
  exact Category.id_comp _

theorem henselianGenericTestAction_mul (G : Ω ≃ₐ[K] Ω) :
    henselianGenericTestAction v w L hc (F * G) =
      (henselianGenericTestAction v w L hc F).comp (henselianGenericTestAction v w L hc G) := by
  apply AddMonoidHom.ext
  intro x
  change relativeTestToPoint (henselianGenericTestAction v w L hc (F * G) x) =
    relativeTestToPoint ((henselianGenericTestAction v w L hc F).comp
      (henselianGenericTestAction v w L hc G) x)
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (F * G).toRingHom) ≫ (relativeTestToPoint x).1 =
    Spec.map (CommRingCat.ofHom F.toRingHom) ≫ Spec.map (CommRingCat.ofHom G.toRingHom) ≫
      (relativeTestToPoint x).1
  have hmap : Spec.map (CommRingCat.ofHom (F * G).toRingHom) =
      Spec.map (CommRingCat.ofHom F.toRingHom) ≫ Spec.map (CommRingCat.ofHom G.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] <;> rfl
  exact (congrArg (fun a : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω) =>
    a ≫ (relativeTestToPoint x).1) hmap).trans (Category.assoc _ _ _)

noncomputable def henselianInertiaFixedTestPoints : AddSubgroup (RelativeTestPoints L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring))) :=
  fixedTestPointSubgroup (fun σ : (henselianResidueAction v w).ker =>
    henselianGenericTestAction v w L hc σ.1)

theorem henselianGenericTestAction_maps_fixed
    (y : RelativeTestPoints L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring))) (hy : y ∈ henselianInertiaFixedTestPoints v w L hc) :
    henselianGenericTestAction v w L hc F y ∈ henselianInertiaFixedTestPoints v w L hc := by
  intro σ
  let δ := F⁻¹ * σ.1 * F
  have hδ : δ ∈ (henselianResidueAction v w).ker := by
    have hσ := MonoidHom.mem_ker.mp σ.2
    apply MonoidHom.mem_ker.mpr
    simp [δ, hσ]
  have hz : henselianGenericTestAction v w L hc δ y = y := hy ⟨δ, hδ⟩
  change henselianGenericTestAction v w L hc σ.1 (henselianGenericTestAction v w L hc F y) = _
  calc
    _ = henselianGenericTestAction v w L hc (σ.1 * F) y :=
      (DFunLike.congr_fun (henselianGenericTestAction_mul v w L hc σ.1 F) y).symm
    _ = henselianGenericTestAction v w L hc (F * δ) y := by simp [δ, ← mul_assoc]
    _ = henselianGenericTestAction v w L hc F (henselianGenericTestAction v w L hc δ y) :=
      DFunLike.congr_fun (henselianGenericTestAction_mul v w L hc F δ) y
    _ = _ := congrArg (henselianGenericTestAction v w L hc F) hz

end Actions

theorem henselian_integral_torsion_restricts_to_fixed
    {K Ω : Type} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [HenselianLocalRing w.valuationSubring]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (n : ℕ) [Etale (L.schemeNsmul n)] :
    let t := Spec.algebraMap v.valuationSubring w.valuationSubring
    let j := Spec.algebraMap w.valuationSubring Ω
    ∀ x : RelativeTestPoints L hc t, n • x = 0 →
      relativeTestRestriction L hc t (j ≫ t) j rfl x ∈ henselianInertiaFixedTestPoints v w L hc := by
  intro t j x hx σ
  let r := Spec.map (CommRingCat.ofHom (residue w.valuationSubring))
  let a := henselianValuationTestAction v w L hc σ.1
  let b := henselianGenericTestAction v w L hc σ.1
  let c := henselianResidueTestAction v w L hc σ.1
  let g := relativeTestRestriction L hc t (j ≫ t) j rfl
  let q := relativeTestRestriction L hc t (r ≫ t) r rfl
  have hc₀ : c = AddMonoidHom.id _ :=
    henselianResidueTestAction_eq_id_of_mem_inertia v w L hc σ.1 (MonoidHom.mem_ker.mp σ.2)
  have ha₀ : n • a x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hq₀ : n • q x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hred : q (a x) = q x := by
    calc
      _ = c (q x) := DFunLike.congr_fun (henselianResidueTestAction_square v w L hc σ.1) x
      _ = _ := DFunLike.congr_fun hc₀ (q x)
  obtain ⟨z, _, hu⟩ := henselianRelativeTorsion_residue_existsUnique L t n (relativeTestToPoint (q x))
    ((relativeTest_nsmul_eq_zero_iff _ _).mp hq₀)
  have ha : a x = x := by
    change relativeTestToPoint (a x) = relativeTestToPoint x
    have hred' : r ≫ (relativeTestToPoint (a x)).1 = (relativeTestToPoint (q x)).1 :=
      congrArg (fun z : RelativeTestPoints L hc (r ≫ t) => (relativeTestToPoint z).1) hred
    exact (hu _ ⟨(relativeTest_nsmul_eq_zero_iff _ _).mp ha₀, hred'⟩).trans
      (hu _ ⟨(relativeTest_nsmul_eq_zero_iff _ _).mp hx, rfl⟩).symm
  change b (g x) = g x
  calc
    _ = g (a x) := (DFunLike.congr_fun (henselianGenericTestAction_square v w L hc σ.1) x).symm
    _ = _ := congrArg g ha

end DotTwoMerel

end Src_DotTwoHenselianActualTestActionsDraft

section Src_DotTwoHenselianArithFrobAtDraft

open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain NumberField
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField
namespace DotTwoMerel
noncomputable section

theorem exists_arithFrobAt_of_henselianFrob
    {L F C Ω : Type} [Field L] [NumberField L] [Field F] [Field C] [Field Ω]
    [Algebra L F] [Algebra L C] [Normal L C] [Algebra F Ω] [Algebra C Ω]
    [Algebra L Ω] [IsScalarTower L F Ω] [IsScalarTower L C Ω] [IsGalois F Ω]
    {Γ Θ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (P : HeightOneSpectrum (𝓞 L)) (iV : 𝓞 L →+* v.valuationSubring)
    (hi : ∀ z : 𝓞 L, algebraMap v.valuationSubring F (iV z) = algebraMap L F (z : L))
    (ek : ResidueField v.valuationSubring ≃+* ((𝓞 L) ⧸ P.asIdeal))
    (hk : ∀ z : 𝓞 L, ek (residue v.valuationSubring (iV z)) = Ideal.Quotient.mk P.asIdeal z)
    (E : FiniteGaloisIntermediateField L C)
    (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ a : ResidueField w.valuationSubring,
      henselianResidueAction v w g a = a ^ Fintype.card (ResidueField v.valuationSubring)) :
    letI : NumberField E := NumberField.of_module_finite L E
    ∃ W : HeightOneSpectrum (𝓞 E), W.under (𝓞 L) = P ∧
      (RingOfIntegers.mapAlgHom (((g.restrictScalars L).restrictNormal C).restrictNormal E)).IsArithFrobAt W.asIdeal := by
  classical
  letI : NumberField E := NumberField.of_module_finite L E
  let V := v.valuationSubring
  let O := w.valuationSubring
  let σ₀ := (g.restrictScalars L).restrictNormal C
  let σE := σ₀.restrictNormal E
  let i : E →+* Ω := (algebraMap C Ω).comp (algebraMap E C)
  let iE := integersToValuationSubring w i
  let red := (residue O).comp iE
  have hact (z : E) : i (σE z) = g (i z) := by
    change algebraMap C Ω (algebraMap E C (σ₀.restrictNormal E z)) =
      g (algebraMap C Ω (algebraMap E C z))
    rw [AlgEquiv.restrictNormal_commutes σ₀ E z]
    exact AlgEquiv.restrictNormal_commutes (g.restrictScalars L) C (algebraMap E C z)
  have hI (z : 𝓞 L) : iE (algebraMap (𝓞 L) (𝓞 E) z) = algebraMap V O (iV z) := by
    apply Subtype.ext
    change algebraMap C Ω (algebraMap E C (algebraMap L E (z : L))) =
      algebraMap O Ω (algebraMap V O (iV z))
    rw [← IsScalarTower.algebraMap_apply L E C, ← IsScalarTower.algebraMap_apply L C Ω,
      ← IsScalarTower.algebraMap_apply V O Ω, IsScalarTower.algebraMap_apply V F Ω,
      hi, ← IsScalarTower.algebraMap_apply L F Ω]
  have hbase (z : 𝓞 L) : red (algebraMap (𝓞 L) (𝓞 E) z) = 0 ↔ z ∈ P.asIdeal := by
    change residue O (iE (algebraMap (𝓞 L) (𝓞 E) z)) = 0 ↔ z ∈ P.asIdeal
    rw [hI, ← Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
    have h0 : residue V (iV z) = 0 ↔ z ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hk]
      constructor
      · intro h
        rw [h, map_zero]
      · intro h
        exact ek.injective (h.trans (map_zero ek).symm)
    rw [map_eq_zero_iff _ (algebraMap (ResidueField V) (ResidueField O)).injective]
    exact h0
  have hq : Nat.card ((𝓞 L) ⧸ P.asIdeal) = Fintype.card (ResidueField V) :=
    (Nat.card_congr ek.symm.toEquiv).trans Nat.card_eq_fintype_card
  have hF (z : 𝓞 E) : red (RingOfIntegers.mapAlgHom σE z) =
      red z ^ Fintype.card (ResidueField V) := by
    have hτ : iE (RingOfIntegers.mapAlgHom σE z) = henselianValuationActionHom v w g (iE z) :=
      Subtype.ext (hact (z : E))
    change residue O (iE (RingOfIntegers.mapAlgHom σE z)) = _
    rw [hτ]
    change residue O ((henselianGalToDecomposition v w g) • iE z) =
      residue O (iE z) ^ Fintype.card (ResidueField V)
    rw [← henselianResidueAction_residue]
    exact hg _
  exact exists_place_arithFrobAt_of_residue_reduction P σE _ red hbase hq hF
end
end DotTwoMerel

end Src_DotTwoHenselianArithFrobAtDraft

section Src_DotTwoHenselianCyclotomicFrobDraft

open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
namespace DotTwoMerel
noncomputable section
theorem cyclotomicMod_val_of_henselianFrob
    {K F C Ω : Type} [Field K] [Field F] [Field C] [Field Ω]
    [Algebra K F] [Algebra K C] [Normal K C] [Algebra F Ω] [Algebra C Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsScalarTower K C Ω] [IsGalois F Ω]
    {Γ Θ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (ℓ : ℕ) [Fact ℓ.Prime] [∀ m : ℕ, HasEnoughRootsOfUnity C (ℓ ^ m)]
    (hℓ : IsUnit (ℓ : v.valuationSubring)) (n q : ℕ) (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ a : ResidueField w.valuationSubring, henselianResidueAction v w g a = a ^ q) :
    let σ := (g.restrictScalars K).restrictNormal C
    ((padicUnitReduce ℓ n (galCyclotomic K C ℓ σ) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) = (q : ZMod (ℓ ^ n)) := by
  intro σ
  let O := w.valuationSubring
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C (ℓ ^ n)
  have htz : IsIntegral ℤ (algebraMap C Ω ζ) :=
    (hζ.isIntegral (pow_pos (Fact.out : ℓ.Prime).pos _)).map (algebraMap C Ω).toIntAlgHom
  let t : O := ⟨algebraMap C Ω ζ,
    (Valuation.valuationSubring.integers w).isIntegral_iff_v_le_one.mp htz.tower_top⟩
  let u := henselianValuationActionHom v w g t
  have hunit : IsUnit ((ℓ ^ n : ℕ) : O) := by
    simpa only [map_pow, map_natCast, Nat.cast_pow] using (hℓ.pow n).map (algebraMap v.valuationSubring O)
  have hn : ((ℓ ^ n : ℕ) : ResidueField O) ≠ 0 := by
    simpa only [map_natCast] using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit
  have hu : algebraMap O Ω u = algebraMap C Ω (σ ζ) :=
    (AlgEquiv.restrictNormal_commutes (g.restrictScalars K) C ζ).symm
  have hF : residue O u = (residue O t) ^ q := by
    change residue O ((henselianGalToDecomposition v w g) • t) = _
    rw [← henselianResidueAction_residue]
    exact hg _
  exact cyclotomicMod_val_eq_of_residue_frob ℓ n q σ hζ (algebraMap C Ω)
    (algebraMap O Ω) (IsFractionRing.injective O Ω) (residue O) hn t u rfl hu hF
end
end DotTwoMerel

end Src_DotTwoHenselianCyclotomicFrobDraft

section Src_DotTwoHenselianFrobeniusDraft

namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring

theorem henselianResidueAction_exists_frobenius
    {K Ω Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)] :
    ∃ F : Ω ≃ₐ[K] Ω, ∀ a : ResidueField z.valuationSubring,
      henselianResidueAction v z F a = a ^ Fintype.card (ResidueField v.valuationSubring) := by
  let k := ResidueField v.valuationSubring
  let kb := ResidueField z.valuationSubring
  letI : Algebra.IsIntegral k kb := henselianResidueExtension_isIntegral v z
  obtain ⟨F, hF⟩ := henselianResidueAction_surjective v z
    (FiniteField.frobeniusAlgEquivOfAlgebraic k kb)
  refine ⟨F, ?_⟩
  intro a
  rw [hF] <;> rfl

theorem henselianResidueAction_restrictNormal_pow
    {K L Ω Γ Δ Θ : Type*} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    [IsGalois K L] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation L Δ) (z : Valuation Ω Θ)
    [v.HasExtension w] [w.HasExtension z] [v.HasExtension z]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (F : Ω ≃ₐ[K] Ω) (q : ℕ)
    (hF : ∀ a : ResidueField z.valuationSubring, henselianResidueAction v z F a = a ^ q)
    (a : ResidueField w.valuationSubring) :
    henselianResidueAction v w (F.restrictNormal L) a = a ^ q := by
  obtain ⟨a, rfl⟩ := residue_surjective a
  rw [henselianResidueAction_residue, ← map_pow]
  apply (ValuationTheory.DiscreteValuationField.Valuation.residue_algebraMap_eq_iff_of_hasExtension
    w z _ _).mp
  have heq : algebraMap w.valuationSubring z.valuationSubring
      ((henselianGalToDecomposition v w (F.restrictNormal L)) • a) =
      (henselianGalToDecomposition v z F) •
        algebraMap w.valuationSubring z.valuationSubring a := by
    apply Subtype.ext
    exact F.restrictNormal_commutes L (a : L)
  rw [heq, map_pow, map_pow]
  exact hF (residue z.valuationSubring (algebraMap w.valuationSubring z.valuationSubring a))

end DotTwoMerel

end Src_DotTwoHenselianFrobeniusDraft

section Src_DotTwoMarkedAffinePowerDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.MarkedAffineTorsionDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft ActualAffineCoordinatesDraft

theorem markedAffinePower_eq_unit_of_frozen_end_rank
    {k : Type u} [Field k] [IsAlgClosed k]
    {G Gbar : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
    (C : ActualAffineCoordinates E.affine)
    (i : G ⟶ Gbar) [IsOpenImmersion i.hom.hom.hom.left]
    (hi : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint Gbar))
    {S D : Type u} [Ring S] [DivisionRing D] [Algebra ℚ D] (b : S → End Gbar)
    (p : ℕ) [CharP k p] [Fact p.Prime]
    (hb1 : b 1 = 1) (hbm : ∀ x y, b (x * y) = b x * b y)
    (hba : ∀ x y, b (x + y) = nativeGroupEndProduct (b x) (b y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {g : ℕ} (hg : 0 < g)
    (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (hG : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    ∃ m : ℕ, (𝟙 E.affine.X) ^ (p ^ m) = 1 := by
  let _ : Algebra.Smooth k C.C := coordinateAlgebraSmooth E C
  have hc := (markedAffine_character_rank_zero E C i hi b p hb1 hbm hba e hg hS hG).2
  exact actualAffinePower_eq_unit_of_groupLike_trivial k C.C p E.affine C.iso hc

end
end DotTwoMerel.MarkedAffineTorsionDraft

end Src_DotTwoMarkedAffinePowerDraft

section Src_DotTwoMarkedDVRModelDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel
noncomputable section

theorem exists_marked_DVR_model
    {K R F : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [Field F] [Algebra R F] [IsFractionRing R F] [Algebra K F]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J) :
    ∃ (Y : Scheme) (f : Y ⟶ Spec (.of R)) (LB : RelativeGroupLaw R f)
      (hc : LB.IsCommutative), NeronModelPropertyBundle R F f ∧
      Nonempty (((Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc)) ≅
        ((Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))) := by
  let j := specGenericFibreInclusion R F
  let b := Spec.algebraMap K F
  let A := (Over.pullback b).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn)
  letI : IsProper A.X.hom := inferInstanceAs (IsProper (pullback.snd X.hom b))
  letI : Smooth A.X.hom := inferInstanceAs (Smooth (pullback.snd X.hom b))
  letI : GeometricallyConnected A.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd X.hom b))
  let G := relativeGroupLawOfBundledCommGrp A
  have hA : AbelianSchemePropertyBundle F A.X.hom :=
    ⟨inferInstance, inferInstance, fun x => A.X.hom.isConnected_preimage_singleton x, ⟨G⟩⟩
  obtain ⟨Y, f, LB, e, hN, hc, he, hemul⟩ :=
    RelativeGroupLaw.exists_neronModel_of_abelian_variety (R := R) F G hA
  letI : IsIso e.1 := he
  exact ⟨Y, f, LB, hc, hN, ⟨RelativeNativeMarkDraft.nativeMark LB hc j A e hemul⟩⟩

end
end DotTwoMerel

end Src_DotTwoMarkedDVRModelDraft

section Src_DotTwoMarkedProperPowerImageDraft

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace DotTwoMerel.MarkedProperPowerImageDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft MarkedAffineTorsionDraft
open ActualAffineCoordinatesDraft (ActualAffineCoordinates)
open NativePowerBaseChangeDraft RankZeroProperPowerImageDraft

abbrev geometricNative {k K : Type u} [Field k] [Field K] [Algebra k K]
    (H : CG k) : CG K :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapCommGrp.obj H

def StrictProperPowerImage {k : Type u} [Field k] (H : CG k) (p g : ℕ) : Prop :=
  ∃ (m : ℕ) (P : CG k) (a : H ⟶ P) (j : P ⟶ H),
    a ≫ j = nativePower H (p ^ m) ∧ IsClosedImmersion j.hom.hom.hom.left ∧
    IsProper P.X.hom ∧ Smooth P.X.hom ∧ GeometricallyConnected P.X.hom ∧
    topologicalKrullDim P.X.left < (g : WithBot ℕ∞)

theorem strictProperPowerImage_of_marked_affine_rank
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    (H : CG k) [Smooth H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    [GeometricallyConnected H.X.hom] {Gbar : CG K}
    (E : ActualChevalley (geometricNative (K := K) H))
    (C : ActualAffineCoordinates E.affine)
    (i : geometricNative (K := K) H ⟶ Gbar) [IsOpenImmersion i.hom.hom.hom.left]
    (hi : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint Gbar))
    {S D : Type u} [Ring S] [DivisionRing D] [Algebra ℚ D] (b : S → End Gbar)
    (p : ℕ) [CharP K p] [Fact p.Prime]
    (hb1 : b 1 = 1) (hbm : ∀ x y, b (x * y) = b x * b y)
    (hba : ∀ x y, b (x + y) = nativeGroupEndProduct (b x) (b y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {g : ℕ} (hg : 0 < g)
    (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (hG : topologicalKrullDim (geometricNative (K := K) H).X.left ≤ (g : WithBot ℕ∞)) :
    StrictProperPowerImage H p g := by
  have hc := (markedAffine_character_rank_zero E C i hi b p hb1 hbm hba e hg hS hG).2
  exact exists_strict_proper_p_power_image H E C p hc hG

end
end DotTwoMerel.MarkedProperPowerImageDraft

end Src_DotTwoMarkedProperPowerImageDraft

section Src_DotTwoMerelEngineAConditionalDraft

namespace MerelMaximalWeilProof

def EngineA : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    ¬ sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let independent := fun r : ℕ =>
      ∃ F : Fin r → E q, (∀ i, lin q (F i)) ∧
        ∀ c : Fin r → ℤ, (∀ (T : O) (p : H T q) (x : H T X),
          letI := G T
          (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0
    (∀ j : ℕ, (independent j ↔ j ≤ 2*g)) →
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ v : H q B, v.left = AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 3 • x = 0 → m h x = x) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 5 • x = 0 → m h x = x) →
    ∀ p : ℕ, (p = 2 ∨ p = 3) →
    ∀ (P : Ideal (NumberField.RingOfIntegers L)) [P.IsMaximal],
      (p : NumberField.RingOfIntegers L) ∈ P →
    let S' := AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers L ⧸ P))
    let O' := CategoryTheory.Over S'
    let H' := fun X Y : O' => Quiver.Hom X Y
    let m' := fun {X Y Z : O'} (f : H' X Y) (g : H' Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt' : O' := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S')
    let AV' := fun (X : O') (G : ∀ Y : O', AddCommGroup (H' Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O') (f : H' Y Z) (u v : H' Z X), m' f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m' f u) (m' f v)
    ∃ (Y : O') (J : ∀ T : O', AddCommGroup (H' T Y)), AV' Y J ∧
      topologicalKrullDim Y.left = g ∧
      letI : AddCommGroup (H B X) := G B
      letI : AddCommGroup (H' pt' Y) := J pt'
      ∃ ρ : H B X →+ H' pt' Y,
        ∀ x : H B X, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0
end MerelMaximalWeilProof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj NumberField BigOperators TensorProduct

namespace DotTwoMerel
namespace EngineAConditionalDraft

noncomputable section

abbrev residueMap (R : Type) [CommRing R] [IsLocalRing R] :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

abbrev geometricResidueMap (R : Type) [CommRing R] [IsLocalRing R] :=
  Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField R)
    (AlgebraicClosure (IsLocalRing.ResidueField R))))

abbrev geometricSpecial {R : Type} [CommRing R] [IsLocalRing R]
    (N : CommGrp (Over (Spec (CommRingCat.of R)))) :=
  (Over.pullback (geometricResidueMap R)).mapCommGrp.obj
    ((Over.pullback (residueMap R)).mapCommGrp.obj N)

def HasSemistableIdentity {R : Type} [CommRing R] [IsLocalRing R]
    (N : CommGrp (Over (Spec (CommRingCat.of R)))) : Prop :=
  ∃ (H : CommGrp (Over (Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField R))))))
    (i : H ⟶ geometricSpecial N),
    IsOpenImmersion i.hom.hom.hom.left ∧
    Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint (geometricSpecial N)) ∧
    Nonempty (SemiabelianExtension H)

abbrev geomBase (K : Type) [Field K] : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

abbrev numberLevel {K : Type} [Field K] (L : IntermediateField K (AlgebraicClosure K)) :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def LevelFixed {K : Type} [Field K]
    {X B : Over (Spec (CommRingCat.of K))} (J : ∀ T, AddCommGroup (T ⟶ X))
    (v : geomBase K ⟶ B) (n : ℕ) : Prop :=
  ∀ h : geomBase K ⟶ geomBase K, h ≫ v = v →
    let _ := J (geomBase K)
    ∀ x : geomBase K ⟶ X, n • x = 0 → h ≫ x = x

def MarkedLevelSemistability : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X)),
    IsProper X.hom → Smooth X.hom → GeometricallyConnected X.hom →
    ∀ (hn : PointAdditionNatural X J)
      (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
      (v : geomBase K ⟶ numberLevel L),
      v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
      LevelFixed J v 3 → LevelFixed J v 5 →
      ∀ (p : ℕ), (p = 2 ∨ p = 3) →
      letI : NumberField L := NumberField.of_module_finite K L
      ∀ (P : Ideal (NumberField.RingOfIntegers L)) [P.IsMaximal],
      (p : NumberField.RingOfIntegers L) ∈ P →
      ∀ (C : NumberFieldCompletedDVR L P p),
      letI := C.rRing
      letI := C.rDomain
      letI := C.rDVR
      letI := C.fField
      letI := C.fAlgebra
      letI := C.fFrac
      ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of C.R))
        (LB : RelativeGroupLaw C.R f) (hc : LB.IsCommutative),
        NeronModelPropertyBundle C.R C.F f →
        Nonempty ((Over.pullback (specGenericFibreInclusion C.R C.F)).mapCommGrp.obj
            (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
          (Over.pullback (Spec.map (CommRingCat.ofHom C.embed))).mapCommGrp.obj
            (levelNativeGroup (numberLevel L) J hn)) →
        HasSemistableIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc)

theorem nativeBaseChange_one {R R' : Type} [CommRing R] [CommRing R']
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (L : RelativeGroupLaw R A.X.hom)
    (hL : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)),
      (relativeGroupLawOfBundledCommGrp A).one t = L.one t)
    (q : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {Y : Scheme.{0}} (t : Y ⟶ Spec (CommRingCat.of R')) :
    (relativeGroupLawOfBundledCommGrp ((Over.pullback q).mapCommGrp.obj A)).one t =
      (L.baseChange q).one t := by
  let Aq := (Over.pullback q).mapCommGrp.obj A
  let T := Over.mk t
  let U := (Over.map q).obj T
  let E : (U ⟶ A.X) ≃* (T ⟶ Aq.X) :=
    adjunctionPointMulEquiv (Over.mapPullbackAdj q) A T
  let D := overHomEquivSchemeHomOver T (pullback.snd A.X.hom q)
  let D0 := overHomEquivSchemeHomOver U A.X.hom
  have hE (z : T ⟶ Aq.X) :
      RelativeGroupLaw.baseChangePointToBase q (D z) = D0 (E.symm z) := by
    obtain ⟨w, rfl⟩ := E.surjective z
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    change (((Over.mapPullbackAdj q).homEquiv T A.X) w).left ≫
      pullback.fst A.X.hom q = w.left
    simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
    exact pullback.lift_fst _ _ _
  apply (RelativeGroupLaw.baseChangePointEquiv (f := A.X.hom) q t).injective
  change RelativeGroupLaw.baseChangePointToBase q (D (1 : T ⟶ Aq.X)) =
    RelativeGroupLaw.baseChangePointToBase q ((L.baseChange q).one t)
  rw [RelativeGroupLaw.baseChangePointToBase_one, hE, map_one]
  exact hL (t ≫ q)

theorem properClosedIdentityFromGeometric {R : Type} [CommRing R] [IsLocalRing R]
    {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
    [Smooth f] [LocallyOfFiniteType f] [QuasiCompact f]
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    {H : CommGrp (Over (Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField R)))))}
    (i : H ⟶ geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    [hiOpen : IsOpenImmersion i.hom.hom.hom.left]
    (hi : Set.range i.hom.hom.hom.left =
      connectedComponent (groupIdentityPoint (geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc))))
    (E : SemiabelianExtension H) [hProjection : IsIso E.projection.hom.hom.hom.left] :
    ∀ (W : Scheme.{0}) (w : W ⟶ pullback f (residueMap R)) [IsOpenImmersion w],
      Set.range w =
        connectedComponent (((LB.baseChange (residueMap R)).one (𝟙 _)).1
          (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
      IsProper (w ≫ pullback.snd f (residueMap R)) := by
  let k := IsLocalRing.ResidueField R
  let Ω := AlgebraicClosure k
  let res := residueMap R
  let q := geometricResidueMap R
  let F := pullback.snd f res
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let A := (Over.pullback res).mapCommGrp.obj N
  let G := geometricSpecial N
  let Ls := LB.baseChange res
  have h0 {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) :
      (relativeGroupLawOfBundledCommGrp N).one t = LB.one t :=
    relativeGroupLawOfGrpObj_grpObjOverMk_one LB t
  have h1 {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) :
      (relativeGroupLawOfBundledCommGrp A).one t = Ls.one t :=
    nativeBaseChange_one N LB h0 res t
  have h2 : (relativeGroupLawOfBundledCommGrp G).one (𝟙 _) =
      (Ls.baseChange q).one (𝟙 _) := nativeBaseChange_one A Ls h1 q (𝟙 _)
  have hpoint : ((Ls.baseChange q).one (𝟙 _)).1 (IsLocalRing.closedPoint Ω) =
      groupIdentityPoint G := by
    rw [← h2]
    rfl
  obtain ⟨U, u, LU, hu, _, _, _, _, hrange, hpre, _, _, _⟩ :=
    Ls.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k
  letI : IsOpenImmersion u := hu
  let ubar := pullback.snd u (pullback.fst F q)
  have hUbar : IsOpenImmersion ubar :=
    inferInstanceAs (IsOpenImmersion (pullback.snd u (pullback.fst F q)))
  have hbar : Set.range ubar = connectedComponent (groupIdentityPoint G) := by
    change Set.range (pullback.snd u (pullback.fst F q)) = _
    rw [Scheme.Pullback.range_snd, hpre Ω q, hpoint] <;> rfl
  have hbarProp : IsProper (ubar ≫ pullback.snd F q) :=
    @proper_identity_component_of_projection_iso Ω _ G H i hiOpen hi E hProjection _ ubar hUbar hbar
  letI : IsProper (pullback.snd (u ≫ F) q) := by
    rw [← pullbackRightPullbackFstIso_inv_snd_snd F q u]
    letI : IsProper (ubar ≫ pullback.snd F q) := hbarProp
    infer_instance
  letI : Surjective q := ⟨fun x =>
    ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  letI : Flat q := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (inferInstanceAs (Module.Flat k Ω)))
  letI : QuasiCompact q := inferInstanceAs (QuasiCompact (geometricResidueMap R))
  letI : IsProper (u ≫ F) := (goodMorphism_smooth_proper_descend_fpqc (u ≫ F) q).2
  intro W w hw hr
  letI : IsOpenImmersion w := hw
  exact proper_of_open_range_eq u w F (hr.trans hrange.symm)

theorem split_over_algClosed {K : Type} [Field K] [IsAlgClosed K]
    (T : CommGrp (Over (Spec (CommRingCat.of K)))) [IsTorus T] :
    ∃ r : ℕ, Nonempty (T ≅ GroupSchemes.splitTorus K r) := by
  obtain ⟨r, hr⟩ := IsTorus.exists_geometric_split (G := T)
  obtain ⟨e⟩ := hr K (𝟙 _)
  let i : GroupSchemes.baseChange (𝟙 (Spec (CommRingCat.of K))) ≅ 𝟭 _ :=
    Functor.mapCommGrpNatIso (Over.pullbackId (X := Spec (CommRingCat.of K))) ≪≫
      Functor.mapCommGrpIdIso
  exact ⟨r, ⟨(i.app T).symm ≪≫ e⟩⟩

theorem fibreAddition_eq_of_mul
    {R : Type} [CommRing R] {Y B : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (G G' : RelativeGroupLaw R f) (hG : G.IsCommutative) (hG' : G'.IsCommutative)
    (hm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G'.mul t x y)
    (j : B ⟶ Spec (CommRingCat.of R)) (T : Over B)
    (x y : T ⟶ Over.mk (pullback.snd f j)) :
    @Add.add _ (overFibreAddCommGroup G hG j T).toAdd x y =
      @Add.add _ (overFibreAddCommGroup G' hG' j T).toAdd x y := by
  let D := overFibreHomEquiv j f T
  have h := overFibreEquiv_add G hG j T x y
  have h' := overFibreEquiv_add G' hG' j T x y
  change D (@Add.add _ (overFibreAddCommGroup G hG j T).toAdd x y) =
    G.mul (T.hom ≫ j) (D x) (D y) at h
  change D (@Add.add _ (overFibreAddCommGroup G' hG' j T).toAdd x y) =
    G'.mul (T.hom ≫ j) (D x) (D y) at h'
  exact D.injective (h.trans ((hm _ _ _).trans h'.symm))

theorem naturalNative_relative_mul
    {K : Type} [CommRing K] (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t X.hom) :
    (overRelativeGroupLaw X J hn).mul t x y =
      (relativeGroupLawOfBundledCommGrp (nativeOfNaturalPointGroups X J hn)).mul t x y := by
  let _ : GrpObj X := (nativeOfNaturalPointGroups X J hn).grp
  let W := Over.mk t
  let E := overPointEquiv X W
  apply E.injective
  change @Add.add _ (J W).toAdd (E x) (E y) =
    E (overHomToSchemeHomOver ((E x) * (E y)))
  have hz (z : W ⟶ X) : E (overHomToSchemeHomOver z) = z :=
    schemeHomOverToOverHom_overHomToSchemeHomOver z
  rw [hz]
  exact (nativeOfNatural_mul X J hn W (E x) (E y)).symm

theorem exactMark_map_add
    {R K : Type} [CommRing R] [Field K]
    (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    {Y B : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    (j : B ⟶ Spec (CommRingCat.of R)) (b : B ⟶ Spec (CommRingCat.of K))
    (e : (Over.pullback b).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
      (Over.pullback j).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (T : Over B) :
    let E := (CommGrp.forget (Over B)).mapIso e
    let G := overRelativeGroupLaw X J hn
    let hG : G.IsCommutative := overRelativeGroupLaw_comm X J hn
    ∀ x y : T ⟶ Over.mk (pullback.snd X.hom b),
      (@Add.add _ (overFibreAddCommGroup G hG b T).toAdd x y) ≫ E.hom =
        @Add.add _ (overFibreAddCommGroup LB hc j T).toAdd (x ≫ E.hom) (y ≫ E.hom) := by
  let A := nativeOfNaturalPointGroups X J hn
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let G := overRelativeGroupLaw X J hn
  let hG : G.IsCommutative := overRelativeGroupLaw_comm X J hn
  let E := (CommGrp.forget (Over B)).mapIso e
  let Aadd := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A)
    (relativeGroupLawOfBundledCommGrp_comm A) b T
  let Nadd := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp N)
    (relativeGroupLawOfBundledCommGrp_comm N) j T
  have hA (x y : T ⟶ Over.mk (pullback.snd X.hom b)) :
      @Add.add _ (overFibreAddCommGroup G hG b T).toAdd x y =
        @Add.add _ Aadd.toAdd x y :=
    fibreAddition_eq_of_mul _ _ _ _ (naturalNative_relative_mul X J hn) b T x y
  have hN (x y : T ⟶ Over.mk (pullback.snd f j)) :
      @Add.add _ (overFibreAddCommGroup LB hc j T).toAdd x y =
        @Add.add _ Nadd.toAdd x y :=
    fibreAddition_eq_of_mul _ _ _ _
      (fun t a b => (relativeGroupLawOfGrpObj_grpObjOverMk_mul LB t a b).symm) j T x y
  let D := bundledFibrePointAddEquiv A N b j e T
  dsimp only
  intro x y
  change (@Add.add _ (overFibreAddCommGroup G hG b T).toAdd x y) ≫ E.hom =
    @Add.add _ (overFibreAddCommGroup LB hc j T).toAdd (x ≫ E.hom) (y ≫ E.hom)
  rw [hA, hN]
  have hD (z : T ⟶ Over.mk (pullback.snd X.hom b)) : D z = z ≫ E.hom :=
    bundledFibrePointAddEquiv_apply A N b j e T z
  have h := D.map_add x y
  change D (@Add.add _ Aadd.toAdd x y) = @Add.add _ Nadd.toAdd (D x) (D y) at h
  rwa [hD, hD, hD] at h

theorem engineA_of_markedLevelSemistability (hss : MarkedLevelSemistability) :
    MerelMaximalWeilProof.EngineA := by
  classical
  unfold MerelMaximalWeilProof.EngineA
  intro K kField kNumber g hg
  try dsimp only
  intro X J hAV hx
  try dsimp only
  intro hs
  try dsimp only
  intro hRank L hL
  try dsimp only
  intro v hv h3 h5 p hp23 P pMax hpP
  try dsimp only
  letI : FiniteDimensional K L := hL
  letI : NumberField L := NumberField.of_module_finite K L
  letI : IsProper X.hom := hAV.1
  letI : Smooth X.hom := hAV.2.1
  letI : GeometricallyConnected X.hom := hAV.2.2.1
  let hn : PointAdditionNatural X J := hAV.2.2.2
  have hp : p.Prime := by
    rcases hp23 with h | h
    · simpa [h] using Nat.prime_two
    · simpa [h] using Nat.prime_three
  obtain ⟨C⟩ := exists_numberFieldCompletedDVR P p hp hpP
  let R := C.R
  let F := C.F
  letI : CommRing R := C.rRing
  letI : IsDomain R := C.rDomain
  letI : IsDiscreteValuationRing R := C.rDVR
  letI : HenselianLocalRing R := C.rHenselian
  letI : Field F := C.fField
  letI : Algebra R F := C.fAlgebra
  letI : IsFractionRing R F := C.fFrac
  letI : CharP (IsLocalRing.ResidueField R) p := C.resChar
  letI : Field ((NumberField.RingOfIntegers L) ⧸ P) := Ideal.Quotient.field P
  let B := numberLevel L
  let c := B.hom
  let d := Spec.map (CommRingCat.ofHom C.embed)
  let b := d ≫ c
  let j := specGenericFibreInclusion R F
  let res := residueMap R
  let q := geometricResidueMap R
  let AQ := nativeOfNaturalPointGroups X J hn
  let AL := levelNativeGroup B J hn
  let AF := (Over.pullback d).mapCommGrp.obj AL
  let eL := LevelPullbackSwapDraft.levelNativeSwap B J hn
  let eA : AF ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    ((Over.pullback d).mapCommGrp.mapIso eL) ≪≫
      ((GroupSchemes.baseChangeCompIso d c).app AQ).symm
  let eAF := (CommGrp.forget _).mapIso eA.symm
  letI : Smooth AF.X.hom := GroupSchemes.property_of_overIso (@Smooth) eAF
    (inferInstanceAs (Smooth (pullback.snd X.hom b)))
  letI : IsProper AF.X.hom := GroupSchemes.property_of_overIso (@IsProper) eAF
    (inferInstanceAs (IsProper (pullback.snd X.hom b)))
  letI : GeometricallyConnected AF.X.hom :=
    GroupSchemes.property_of_overIso (@GeometricallyConnected) eAF
      (inferInstanceAs (GeometricallyConnected (pullback.snd X.hom b)))
  let LA := relativeGroupLawOfBundledCommGrp AF
  have hAF : AbelianSchemePropertyBundle F AF.X.hom :=
    ⟨inferInstance, inferInstance, fun x => AF.X.hom.isConnected_preimage_singleton x, ⟨LA⟩⟩
  obtain ⟨Y, f, LB, e, hN, hc, he, hemul⟩ :=
    RelativeGroupLaw.exists_neronModel_of_abelian_variety (R := R) F LA hAF
  letI : Smooth f := hN.smooth
  letI : LocallyOfFiniteType f := hN.locallyOfFiniteType
  letI : QuasiCompact f := hN.quasiCompact
  letI : IsIso e.1 := he
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  letI : Smooth N.X.hom := hN.smooth
  let mark := RelativeNativeMarkDraft.nativeMark LB hc j AF e hemul
  have mp := RelativeNativeMarkDraft.nativeMarkedGenericRestriction_bijective N AF mark hN.neronMapping
  let eTot : (Over.pullback j).mapCommGrp.obj N ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    mark ≪≫ eA
  let I : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j) :=
    (CommGrp.forget _).mapIso eTot.symm
  let hI := exactMark_map_add X J hn LB hc j b eTot.symm (Over.mk (𝟙 _))
  letI : IsProper (pullback.snd f j) := GroupSchemes.property_of_overIso (@IsProper)
    ((CommGrp.forget _).mapIso mark.symm) (inferInstanceAs (IsProper AF.X.hom))
  letI : GeometricallyConnected (pullback.snd f j) :=
    GroupSchemes.property_of_overIso (@GeometricallyConnected)
      ((CommGrp.forget _).mapIso mark.symm) (inferInstanceAs (GeometricallyConnected AF.X.hom))
  have hBK : AbelianSchemePropertyBundle F (pullback.snd f j) :=
    ⟨inferInstance, inferInstance, fun x => (pullback.snd f j).isConnected_preimage_singleton x,
      ⟨LB.genericFibre F⟩⟩
  have hSS : HasSemistableIdentity N :=
    hss K X J hAV.1 hAV.2.1 hAV.2.2.1 hn L v hv h3 h5 p hp23 P hpP C Y f LB hc hN ⟨mark⟩
  obtain ⟨H, i, hi, hrange, ⟨E⟩⟩ := hSS
  letI : IsOpenImmersion i.hom.hom.hom.left := hi
  let Gk := (Over.pullback res).mapCommGrp.obj N
  let Gbar := geometricSpecial N
  let SEnd := ↥(naturalAdditiveEndSubring (B := B) J hn)
  let a0 : SEnd → End Gk := levelModelSpecialEnd B J hn j d res N mark mp
  let ma := (Over.pullback q).mapCommGrp.mapEnd (X := Gk)
  let a : SEnd → End Gbar := fun z => ma (a0 z)
  have hOne : a 1 = 1 := by
    change ma (a0 1) = 1
    rw [show a0 1 = 1 from levelModelSpecialEnd_one B J hn j d res N mark mp, map_one]
  have hMul (x y : SEnd) : a (x * y) = a x * a y := by
    change ma (a0 (x * y)) = ma (a0 x) * ma (a0 y)
    rw [show a0 (x * y) = a0 x * a0 y from levelModelSpecialEnd_mul B J hn j d res N mark mp x y,
      map_mul]
  have hAdd (x y : SEnd) : a (x + y) = nativeGroupEndProduct (a x) (a y) := by
    change ma (a0 (x + y)) = nativeGroupEndProduct (ma (a0 x)) (ma (a0 y))
    rw [show a0 (x + y) = nativeGroupEndProduct (a0 x) (a0 y) from
      levelModelSpecialEnd_add B J hn j d res N mark mp x y]
    exact mapCommGrp_end_product (Over.pullback q) _ _
  let κ := (geomBase K).hom
  letI : IsIntegralHom κ := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    rw [IsIntegralHom.SpecMap_iff]
    intro x
    exact Algebra.IsIntegral.isIntegral (R := K) x
  have hRank' : ∀ n : ℕ, (∃ A : Fin n → NaturalAdditivePointFamily (Over.mk κ) X J,
      ∀ z : Fin n → ℤ, (∀ T : Over (Spec (CommRingCat.of K)),
        ∀ (u : T ⟶ Over.mk κ) (x : T ⟶ X), let _ := J T
        (∑ s, z s • (A s).1.1 T u x) = 0) → ∀ s, z s = 0) ↔ n ≤ 2 * g := by
    intro n
    rw [← hRank n]
    constructor
    · rintro ⟨A, ha⟩
      exact ⟨fun s => (A s).1.1, fun s => ⟨(A s).1.2, (A s).2⟩, ha⟩
    · rintro ⟨A, ha, hb⟩
      exact ⟨fun s => ⟨⟨A s, (ha s).1⟩, (ha s).2⟩, hb⟩
  obtain ⟨eSR⟩ := naturalEndRestrictEquiv_of_level_three K g hg X J hAV hx L hL v hv h3
  obtain ⟨r, ⟨eT⟩⟩ := split_over_algClosed E.torus
  let eCar : pullback f j ≅ pullback X.hom b := ((Over.forget _).mapIso I).symm
  have hFullDim : topologicalKrullDim ↥(pullback f (q ≫ res) : Scheme.{0}) = g :=
    model_special_fibre_dimension_of_generic_iso LB (overRelativeGroupLaw X J hn) j b (q ≫ res)
      eCar g hx
  let eGeom := pullbackLeftPullbackSndIso f res q
  have hGbar : topologicalKrullDim Gbar.X.left = g :=
    (IsHomeomorph.topologicalKrullDim_eq _ eGeom.hom.homeomorph.isHomeomorph).trans hFullDim
  have hDim : topologicalKrullDim H.X.left ≤ (g : WithBot ℕ∞) :=
    i.hom.hom.hom.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hGbar.le
  letI : IsIso E.projection.hom.hom.hom.left :=
    semiabelian_projection_isIso_of_frozen_endomorphisms κ J hn g (by omega) hx hs hRank'
      E eT eSR (identityActionOfEnd i hrange a) (identityActionOfEnd_one i hrange a hOne)
      (identityActionOfEnd_mul i hrange a hMul) (identityActionOfEnd_add i hrange a hAdd) hDim
  have hProper := properClosedIdentityFromGeometric LB hc i hrange E
  obtain ⟨hAB, hGC⟩ := LB.abelianSchemeAndGeometricallyConnected_of_neronModel_of_proper_fibres
    F hN hBK hProper
  letI : IsProper f := hAB.proper
  letI : GeometricallyConnected f := hGC
  obtain ⟨Z, Jz, hpZ, hsZ, hcZ, hnZ, hdimZ, ρ, hρ⟩ :=
    model_receiver_of_good_model_on_field_points_exact_residue X J hn LB hc
      c b C.embed rfl I hI C.residueEquiv g hx p hp
  exact ⟨Z, Jz, ⟨hpZ, hsZ, hcZ, hnZ⟩, hdimZ, ρ, hρ⟩

end
end EngineAConditionalDraft
end DotTwoMerel

end Src_DotTwoMerelEngineAConditionalDraft
