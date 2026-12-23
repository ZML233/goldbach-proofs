import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Set
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoChevalleyPort002

section

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open scoped AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint
open scoped AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint.ChartData

universe u

noncomputable section

private theorem reduced_image {X Y : Scheme.{u}} [IsReduced X]
    (f : X ⟶ Y) [QuasiCompact f] : IsReduced f.image := by
  have hcov : ∀ U : Y.affineOpens, IsReduced (f.ker.subschemeCover.openCover.X U) := by
    intro U
    have : IsReduced (Γ(Y, (U : Y.Opens)) ⧸ f.ker.ideal U) := by
      have : IsReduced (Γ(Y, (U : Y.Opens)) ⧸ RingHom.ker (f.app U).hom) :=
        isReduced_of_injective (RingHom.kerLift (f.app U).hom) (RingHom.kerLift_injective _)
      exact isReduced_of_injective (Ideal.quotEquivOfEq (f.ker_apply U))
        (Ideal.quotEquivOfEq (f.ker_apply U)).injective
    change IsReduced (Spec (.of (Γ(Y, (U : Y.Opens)) ⧸ f.ker.ideal U)))
    infer_instance
  exact @IsReduced.of_openCover f.image f.ker.subschemeCover.openCover hcov

namespace ChartData

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

abbrev Vu : D.X'.Opens := D.π ⁻¹ᵁ D.Uo

omit [IsNoetherianRing A] [IsIntegral X] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] in
lemma range_ψ'_subset_Vu : Set.range D.ψ' ⊆ Set.range D.Vu.ι := by
  rintro _ ⟨u, rfl⟩
  rw [Scheme.Opens.range_ι]
  change D.π.base (D.ψ'.base u) ∈ D.Uo
  rw [← Scheme.Hom.comp_apply, D.ψ'_π]
  exact u.2

def ψu : (D.Uo : Scheme.{u}) ⟶ (D.Vu : Scheme.{u}) :=
  IsOpenImmersion.lift D.Vu.ι D.ψ' D.range_ψ'_subset_Vu

omit [IsNoetherianRing A] [IsIntegral X] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] in
@[local simp] lemma ψu_ι : D.ψu ≫ D.Vu.ι = D.ψ' := IsOpenImmersion.lift_fac ..

scoped instance : IsOpenImmersion D.ψu := by
  have : IsOpenImmersion (D.ψu ≫ D.Vu.ι) := by rw [ψu_ι]; infer_instance
  exact IsOpenImmersion.of_comp D.ψu D.Vu.ι

omit [IsNoetherianRing A] [IsIntegral X] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] in
lemma ψu_restrict : D.ψu ≫ (D.π ∣_ D.Uo) = 𝟙 _ := by
  rw [← cancel_mono D.Uo.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ψu_ι, ψ'_π,
    Category.id_comp]

scoped instance : IsClosedImmersion D.ψu := by
  have : IsClosedImmersion (D.ψu ≫ (D.π ∣_ D.Uo)) := by rw [ψu_restrict]; infer_instance
  exact IsClosedImmersion.of_comp (f := D.ψu) (g := D.π ∣_ D.Uo)

scoped instance nonempty_Vu : Nonempty (D.Vu : Scheme.{u}) := ⟨D.ψu.base (Classical.arbitrary _)⟩

scoped instance isIso_ψu : IsIso D.ψu := by
  have : IsIntegral (D.Vu : Scheme.{u}) := isIntegral_of_isOpenImmersion D.Vu.ι
  have hclopen : IsClopen (Set.range D.ψu.base) :=
    ⟨D.ψu.isClosedEmbedding.isClosed_range, D.ψu.isOpenEmbedding.isOpen_range⟩
  have huniv : Set.range D.ψu.base = Set.univ := hclopen.eq_univ (Set.range_nonempty _)
  have : Epi D.ψu.base := (TopCat.epi_iff_surjective _).mpr (Set.range_eq_univ.mp huniv)
  exact (isIso_iff_isOpenImmersion_and_epi_base _).mpr ⟨inferInstance, ‹_›⟩

omit [IsSeparated f] in
theorem isIso_restrict_Uo : IsIso (D.π ∣_ D.Uo) := by
  rw [IsIso.eq_inv_of_hom_inv_id D.ψu_restrict]
  infer_instance

omit [IsNoetherianRing A] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
lemma Uo_ne_bot : D.Uo ≠ ⊥ := by
  intro h
  obtain ⟨x, hx⟩ := D.Uo_nonempty
  rw [h] at hx
  exact hx

scoped instance isReduced_P : IsReduced D.ιι.image :=
  reduced_image D.ιι

scoped instance irreducibleSpace_P : IrreducibleSpace D.ιι.image := by
  have h : IsIrreducible (D.ιι.ker.support : Set D.PiS) := by
    rw [Scheme.Hom.support_ker, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ D.ιι.continuous.continuousOn).closure
  exact Subtype.irreducibleSpace h

scoped instance isIntegral_P : IsIntegral D.ιι.image :=
  isIntegral_of_irreducibleSpace_of_isReduced _

include D in
theorem chow_bir :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
    IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
    IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) := by
  have : IsProper D.prπ := ProjSpace.isProper_prodOverπ A D.e
  exact ⟨D.X', D.ιι.image, D.π, D.ιι.toImage, D.ιι.imageι ≫ D.prπ, inferInstance, inferInstance,
    inferInstance, inferInstance, by rw [← Category.assoc, Scheme.Hom.toImage_imageι, π_comp_f],
    inferInstance, inferInstance, D.Uo, D.Uo_ne_bot, D.isIso_restrict_Uo⟩

end ChartData

theorem main_bir {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨D⟩ := nonempty_chartData f
  exact D.chow_bir

end

end SolCHint
end Compactification
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Compactification AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open scoped AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint
open scoped AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint.ChartData
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) :=
  AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint.main_bir f
end
end

section

namespace AbelianVarieties.NOSProofs.GraphCompactification

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology

universe u

noncomputable section

namespace AlgebraicGeometry
namespace GraphClosure

variable {P Y S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) (U : P.Opens) (g : (U : Scheme.{u}) ⟶ Y)
  (hg : g ≫ q = U.ι ≫ p)

abbrev Yp : Scheme.{u} := pullback p q

def Γ : (U : Scheme.{u}) ⟶ Yp p q := pullback.lift U.ι g hg.symm

@[local simp] lemma Γ_fst : Γ p q U g hg ≫ pullback.fst p q = U.ι := pullback.lift_fst ..
@[local simp] lemma Γ_snd : Γ p q U g hg ≫ pullback.snd p q = g := pullback.lift_snd ..

scoped instance isImmersion_Γ : IsImmersion (Γ p q U g hg) := by
  have : IsImmersion (Γ p q U g hg ≫ pullback.fst p q) := by rw [Γ_fst]; infer_instance
  exact IsImmersion.of_comp _ (pullback.fst p q)

scoped instance quasiCompact_Γ [IsSeparated q] [QuasiCompact U.ι] :
    QuasiCompact (Γ p q U g hg) := by
  have : QuasiCompact (Γ p q U g hg ≫ pullback.fst p q) := by rw [Γ_fst]; infer_instance
  exact QuasiCompact.of_comp _ (pullback.fst p q)

abbrev P' : Scheme.{u} := (Γ p q U g hg).image

abbrev α : P' p q U g hg ⟶ Yp p q := (Γ p q U g hg).imageι

abbrev s : (U : Scheme.{u}) ⟶ P' p q U g hg := (Γ p q U g hg).toImage

def β : P' p q U g hg ⟶ P := α p q U g hg ≫ pullback.fst p q

def g' : P' p q U g hg ⟶ Y := α p q U g hg ≫ pullback.snd p q

lemma s_α : s p q U g hg ≫ α p q U g hg = Γ p q U g hg := (Γ p q U g hg).toImage_imageι

@[local simp] lemma s_β : s p q U g hg ≫ β p q U g hg = U.ι := by
  rw [β, ← Category.assoc, s_α, Γ_fst]

@[local simp] lemma s_g' : s p q U g hg ≫ g' p q U g hg = g := by
  rw [g', ← Category.assoc, s_α, Γ_snd]

lemma g'_q : g' p q U g hg ≫ q = β p q U g hg ≫ p := by
  simp only [g', β, Category.assoc, pullback.condition]

scoped instance isProper_β [IsProper q] : IsProper (β p q U g hg) := by unfold β; infer_instance

scoped instance isReduced_P' [IsReduced P] [IsSeparated q] [QuasiCompact U.ι] :
    IsReduced (P' p q U g hg) :=
  AlgebraicCurves.Geometry.Schemes.Proofs.Compactification.SolCHint.reduced_image
    (Γ p q U g hg)

scoped instance irreducibleSpace_P' [IrreducibleSpace P] [IsSeparated q] [QuasiCompact U.ι]
    [Nonempty (U : Scheme.{u})] : IrreducibleSpace (P' p q U g hg) := by
  have : IrreducibleSpace (U : Scheme.{u}) := by
    have : IsPreirreducible ((U : Set P)) :=
      (IrreducibleSpace.isIrreducible_univ P).2.open_subset U.2
      (Set.subset_univ _)
    have : PreirreducibleSpace U := (isPreirreducible_iff_preirreducibleSpace).mp this
    exact ⟨inferInstance⟩
  have h : IsIrreducible ((Γ p q U g hg).ker.support : Set (Yp p q)) := by
    rw [Scheme.Hom.support_ker, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _
      (Γ p q U g hg).continuous.continuousOn).closure
  exact Subtype.irreducibleSpace h

scoped instance isIntegral_P' [IsIntegral P] [IsSeparated q] [QuasiCompact U.ι]
    [Nonempty (U : Scheme.{u})] :
    IsIntegral (P' p q U g hg) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

abbrev W : (Yp p q).Opens := pullback.fst p q ⁻¹ᵁ U

lemma range_Γ_subset : Set.range (Γ p q U g hg) ⊆ (W p q U : Set (Yp p q)) := by
  rintro _ ⟨x, rfl⟩
  change (pullback.fst p q) (Γ p q U g hg x) ∈ U
  rw [← Scheme.Hom.comp_apply, Γ_fst]
  exact x.2

def ΓW : (U : Scheme.{u}) ⟶ (W p q U : Scheme.{u}) :=
  IsOpenImmersion.lift (W p q U).ι (Γ p q U g hg) (by
    rw [Scheme.Opens.range_ι]; exact range_Γ_subset p q U g hg)

@[local simp] lemma ΓW_ι : ΓW p q U g hg ≫ (W p q U).ι = Γ p q U g hg :=
  IsOpenImmersion.lift_fac _ _ _

lemma ΓW_fstRes : ΓW p q U g hg ≫ (pullback.fst p q ∣_ U) = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ΓW_ι, Γ_fst,
    Category.id_comp]

scoped instance isClosedImmersion_ΓW [IsSeparated q] : IsClosedImmersion (ΓW p q U g hg) := by
  have : IsClosedImmersion (ΓW p q U g hg ≫ (pullback.fst p q ∣_ U)) := by
    rw [ΓW_fstRes]; infer_instance
  exact IsClosedImmersion.of_comp (ΓW p q U g hg) (pullback.fst p q ∣_ U)

lemma closure_range_Γ_inter_subset [IsSeparated q] :
    closure (Set.range (Γ p q U g hg)) ∩ (W p q U : Set (Yp p q)) ⊆ Set.range (Γ p q U g hg) := by
  rintro y ⟨hy, hyW⟩
  have hcl : IsClosed (Set.range (ΓW p q U g hg)) :=
    (ΓW p q U g hg).isClosedEmbedding.isClosed_range
  have hemb := (W p q U).ι.isOpenEmbedding
  obtain ⟨w, rfl⟩ : y ∈ Set.range (W p q U).ι := by rw [Scheme.Opens.range_ι]; exact hyW
  have hw : w ∈ closure (Set.range (ΓW p q U g hg)) := by
    have : Set.range (Γ p q U g hg) = (W p q U).ι '' Set.range (ΓW p q U g hg) := by
      rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, ΓW_ι]
    rw [hemb.isEmbedding.closure_eq_preimage_closure_image, ← this]
    exact hy
  rw [hcl.closure_eq] at hw
  obtain ⟨x, rfl⟩ := hw
  exact ⟨x, by rw [← Scheme.Hom.comp_apply, ΓW_ι]⟩

lemma range_s_eq [IsSeparated q] [QuasiCompact U.ι] :
    Set.range (s p q U g hg) = (β p q U g hg) ⁻¹' (U : Set P) := by
  apply subset_antisymm
  · rintro _ ⟨x, rfl⟩
    change (β p q U g hg) (s p q U g hg x) ∈ U
    rw [← Scheme.Hom.comp_apply, s_β]
    exact x.2
  · intro z hz
    have h1 : (α p q U g hg) z ∈ closure (Set.range (Γ p q U g hg)) := by
      rw [← Scheme.Hom.support_ker (Γ p q U g hg),
        ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    have h2 : (α p q U g hg) z ∈ (W p q U : Set (Yp p q)) := hz
    obtain ⟨x, hx⟩ := closure_range_Γ_inter_subset p q U g hg ⟨h1, h2⟩
    refine ⟨x, (α p q U g hg).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, s_α, hx]

end AlgebraicGeometry.GraphClosure

end

end GraphCompactification
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GraphCompactification
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology
universe u
open AbelianVarieties.NOSProofs.GraphCompactification.AlgebraicGeometry.GraphClosure in
theorem AlgebraicGeometry.exists_isProper_isOpenImmersion_range_eq_preimage_comp_eq_of_isProper
    {P Y S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) [IsProper q] [IsIntegral P]
    (U : P.Opens) [QuasiCompact U.ι] (hU : (U : Set P).Nonempty)
    (g : (U : Scheme.{u}) ⟶ Y) (hg : g ≫ q = U.ι ≫ p) :
    ∃ (P' : Scheme.{u}) (β : P' ⟶ P) (s : (U : Scheme.{u}) ⟶ P') (g' : P' ⟶ Y),
      IsIntegral P' ∧ IsProper β ∧ IsOpenImmersion s ∧ s ≫ β = U.ι ∧
      Set.range s.base = β.base ⁻¹' (U : Set P) ∧ s ≫ g' = g ∧ g' ≫ q = β ≫ p := by
  have : Nonempty (U : Scheme.{u}) := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨(⟨x, hx⟩ : U)⟩
  exact ⟨P' p q U g hg, β p q U g hg, s p q U g hg, g' p q U g hg, inferInstance, inferInstance,
    inferInstance, s_β p q U g hg, range_s_eq p q U g hg, s_g' p q U g hg, g'_q p q U g hg⟩
end
end

section

namespace AbelianVarieties.NOSProofs.VarietyNormalization
open AlgebraicGeometry

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

namespace AlgebraicGeometry
namespace NormalizationOfVariety

section Algebra

theorem exists_ringKrullDim_eq_natCast (k : Type u) [Field k] (A : Type u) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) := by
  have h := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := k) (S := A))
  refine ⟨n, ?_⟩
  rw [h, hn, Cardinal.toENat_nat]
  exact WithBot.coe_natCast n

theorem enat_eq_of_add_natCast_eq {a b : ℕ∞} {m : ℕ}
    (h : (a : WithBot ℕ∞) + (m : WithBot ℕ∞) = (b : WithBot ℕ∞) + (m : WithBot ℕ∞)) : a = b := by
  rw [← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
  exact (ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top m)) h

theorem height_eq_height_comap (k : Type u) [Field k] {A B : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [Module.Finite A B] [FaithfulSMul A B] (Q : Ideal B) [Q.IsPrime] :
    Q.height = (Q.comap (algebraMap A B)).height := by
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.IsIntegral A B := inferInstance
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  set P : Ideal A := Q.comap (algebraMap A B) with hP
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hdim : ringKrullDim B = ringKrullDim A := by
    have h1 := trdeg_add_eq k A (A := B)
    rw [trdeg_eq_zero (R := A) (A := B), add_zero] at h1
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B,
      Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A, h1]
  have hquot : ringKrullDim (B ⧸ Q) = ringKrullDim (A ⧸ P) := by
    have : Algebra.IsIntegral (A ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.quotient
    have hinj : Function.Injective (algebraMap (A ⧸ P) (B ⧸ Q)) :=
      Ideal.quotientMap_injective
    have h1 : ringKrullDim (A ⧸ P) ≤ ringKrullDim (B ⧸ Q) :=
      Algebra.IsIntegral.ringKrullDim_le_of_injective hinj
    have h2 : ringKrullDim (B ⧸ Q) ≤ ringKrullDim (A ⧸ P) :=
      ringKrullDim_le_of_ringHom_isIntegral (algebraMap (A ⧸ P) (B ⧸ Q))
        (algebraMap_isIntegral_iff.mpr inferInstance)
    exact le_antisymm h2 h1
  have hB := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
  have hA := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k P
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P)
  rw [hquot, hm, hdim, ← hA, hm] at hB
  exact enat_eq_of_add_natCast_eq hB

theorem integralClosure_transport {A K L : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing L] [Algebra A L] (e : K ≃ₐ[A] L)
    (hfin : Module.Finite A (integralClosure A K)) :
    IsFractionRing A L ∧ Module.Finite A (integralClosure A L) ∧
      IsDomain (integralClosure A L) ∧ IsIntegrallyClosed (integralClosure A L) := by
  have : IsFractionRing A L := IsLocalization.isLocalization_of_algEquiv _ e
  let Φ : integralClosure A K ≃ₐ[A] integralClosure A L :=
    (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))
  have h1 : Module.Finite A (integralClosure A L) := Module.Finite.equiv Φ.toLinearEquiv
  have : IsDomain (integralClosure A K) := inferInstance
  have h2 : IsDomain (integralClosure A L) :=
    Function.Injective.isDomain Φ.symm.toAlgHom.toRingHom Φ.symm.injective
  have h3 : IsIntegrallyClosed (integralClosure A K) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  have h4 : IsIntegrallyClosed (integralClosure A L) := IsIntegrallyClosed.of_equiv Φ.toRingEquiv
  exact ⟨inferInstance, h1, h2, h4⟩

theorem bijective_algebraMap_integralClosure {A L : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing L] [Algebra A L] [IsFractionRing A L] :
    Function.Bijective (algebraMap A (integralClosure A L)) := by
  have hbot : integralClosure A L = ⊥ :=
    (IsIntegrallyClosedIn.integralClosure_eq_bot_iff L (IsFractionRing.injective A L)).mpr
      ((isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance)
  refine ⟨fun a b hab => IsFractionRing.injective A L
    (congrArg (fun x : integralClosure A L => (x : L)) hab), fun x => ?_⟩
  have hx : (x : L) ∈ (⊥ : Subalgebra A L) := hbot ▸ x.2
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
  exact ⟨a, Subtype.ext ha⟩

end Algebra

theorem subsingleton_sections_of_eq_bot (X : Scheme.{u}) {U : X.Opens} (h : U = ⊥) :
    Subsingleton Γ(X, U) :=
  CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty h)

theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(X, U)) (h : hU.fromSpec.base p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec.base p, h⟩ = p := by
  apply hU.fromSpec.isOpenEmbedding.injective
  exact hU.fromSpec_primeIdealOf ⟨_, h⟩

theorem ringKrullDim_stalk_eq_height {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) = (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.presheaf.stalk x)

theorem isIntegrallyClosed_localization_of_stalk {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) (h : hU.fromSpec.base p ∈ U)
    (hn : IsIntegrallyClosed (X.presheaf.stalk (hU.fromSpec.base p))) :
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base p)) :=
    (X.presheaf.germ U _ h).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec.base p))
      (hU.primeIdealOf ⟨_, h⟩).asIdeal := hU.isLocalization_stalk ⟨_, h⟩
  rw [primeIdealOf_fromSpec hU p h] at hloc
  let e : Localization.AtPrime p.asIdeal ≃ₐ[Γ(X, U)] X.presheaf.stalk (hU.fromSpec.base p) :=
    IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

theorem ringKrullDim_stalk_Spec (R : CommRingCat.{u}) (t : PrimeSpectrum R) :
    ringKrullDim ((Spec R).presheaf.stalk t) = t.asIdeal.height := by
  let : Algebra R ((Spec R).presheaf.stalk t) := StructureSheaf.stalkAlgebra R t
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk t) t.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R t
  exact IsLocalization.AtPrime.ringKrullDim_eq_height t.asIdeal _

theorem isIntegrallyClosed_stalk_Spec (R : CommRingCat.{u}) [IsDomain R] [IsIntegrallyClosed R]
    (t : PrimeSpectrum R) : IsIntegrallyClosed ((Spec R).presheaf.stalk t) := by
  let : Algebra R ((Spec R).presheaf.stalk t) := StructureSheaf.stalkAlgebra R t
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk t) t.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R t
  exact isIntegrallyClosed_of_isLocalization ((Spec R).presheaf.stalk t) t.asIdeal.primeCompl
    t.asIdeal.primeCompl_le_nonZeroDivisors

theorem isIso_morphismRestrict_of_chart {X Y : Scheme.{u}} (g : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {R : CommRingCat.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (hrange : (g ⁻¹ᵁ U : Set X) = Set.range c.base) (φ : Γ(Y, U) ⟶ R) [IsIso φ]
    (hc : c ≫ g = Spec.map φ ≫ hU.fromSpec) : IsIso (g ∣_ U) := by
  let e : Spec R ≅ (g ⁻¹ᵁ U : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq c (g ⁻¹ᵁ U).ι (by rw [Scheme.Opens.range_ι]; exact hrange.symm)
  have he : e.hom ≫ (g ⁻¹ᵁ U).ι = c := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h1 : e.hom ≫ (g ∣_ U) = Spec.map φ ≫ hU.isoSpec.inv := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc]
    rw [morphismRestrict_ι, ← Category.assoc, he, hc, IsAffineOpen.isoSpec_inv_ι]
  have h2 : g ∣_ U = e.inv ≫ Spec.map φ ≫ hU.isoSpec.inv := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]
  infer_instance

section Chart

variable {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))

theorem chart_finiteType [LocallyOfFiniteType q] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI : Algebra k Γ(Y, U) := q.sectionsAlgebra U
    Algebra.FiniteType k Γ(Y, U) := by
  have h1 : (q.appLE ⊤ U le_top).hom.FiniteType :=
    q.finiteType_appLE (isAffineOpen_top _) hU le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem preimage_fromSpecStalk_genericPoint_eq_top [IsIntegral Y] (U : Y.Opens)
    (hUne : (U : Set Y).Nonempty) :
    (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ := by
  have hη : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.2).mpr
    (by obtain ⟨y, hy⟩ := hUne; exact ⟨y, Set.mem_univ _, hy⟩)
  refine eq_top_iff.mpr fun pt _ => ?_
  have hsub : Subsingleton (PrimeSpectrum Y.functionField) := inferInstance
  have hpt : pt = IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y)) :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) pt _
  change (Y.fromSpecStalk (genericPoint Y)).base pt ∈ U
  rw [hpt, Scheme.fromSpecStalk_closedPoint]
  exact hη

include q in
theorem chart_facts [IsIntegral Y] [LocallyOfFiniteType q] (U : Y.Opens) (hU : IsAffineOpen U)
    (hUne : (U : Set Y).Nonempty) :
    let : Algebra Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
      ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    IsFractionRing Γ(Y, U) Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) ∧
      Module.Finite Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) ∧
      IsDomain (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) ∧
      IsIntegrallyClosed (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := by
  intro algL
  have : Nonempty U := by obtain ⟨y, hy⟩ := hUne; exact ⟨⟨y, hy⟩⟩
  have hη : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.2).mpr
    (by obtain ⟨y, hy⟩ := hUne; exact ⟨y, Set.mem_univ _, hy⟩)
  have htop : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ :=
    preimage_fromSpecStalk_genericPoint_eq_top U hUne
  let eKL : Y.functionField ≅
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso (Y.presheaf.stalk (genericPoint Y))).symm ≪≫
      (Spec (Y.presheaf.stalk (genericPoint Y))).presheaf.mapIso (eqToIso htop).op
  have happ : (Y.fromSpecStalk (genericPoint Y)).app U =
      Y.presheaf.germ U (genericPoint Y) hη ≫ eKL.hom := by
    rw [Scheme.fromSpecStalk_app hη]
    simp only [eKL, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    rw [show (homOfLE le_top : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U ⟶ ⊤) = eqToHom htop from
      Subsingleton.elim _ _]
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  let eA : Y.functionField ≃ₐ[Γ(Y, U)]
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    AlgEquiv.ofRingEquiv (f := eKL.commRingCatIsoToRingEquiv) (fun a => by
      change eKL.hom (Y.germToFunctionField U a) = ((Y.fromSpecStalk (genericPoint Y)).app U) a
      rw [happ]
      rfl)
  let : Algebra k Γ(Y, U) := q.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(Y, U) := chart_finiteType q hU
  have hfin : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Y.functionField) :=
    IsIntegralClosure.finite_of_finiteType k Γ(Y, U) Y.functionField Y.functionField
      (integralClosure Γ(Y, U) Y.functionField)
  exact integralClosure_transport eA hfin

end Chart

section Main

variable {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
  [IsIntegral Y] [LocallyOfFiniteType q]

theorem chart (U : Y.Opens) (hU : IsAffineOpen U) :
    let : Algebra Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
      ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    ∃ cU : Spec (CommRingCat.of (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))) ⟶
        (Y.fromSpecStalk (genericPoint Y)).normalization,
      IsOpenImmersion cU ∧
      ((Y.fromSpecStalk (genericPoint Y)).fromNormalization ⁻¹ᵁ U :
          Set (Y.fromSpecStalk (genericPoint Y)).normalization) = Set.range cU.base ∧
      cU ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
          Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))) ≫
          hU.fromSpec := by
  intro sectionAlgebra
  refine ⟨(Y.fromSpecStalk (genericPoint Y)).normalizationOpenCover.f ⟨U, hU⟩,
    by exact (Y.fromSpecStalk (genericPoint Y)).normalizationOpenCover.map_prop ⟨U, hU⟩, ?_, ?_⟩
  · have h := (Y.fromSpecStalk (genericPoint Y)).fromNormalization_preimage ⟨U, hU⟩
    change (Y.fromSpecStalk (genericPoint Y)).fromNormalization ⁻¹ᵁ U = _ at h
    rw [h]
    rfl
  · exact (Y.fromSpecStalk (genericPoint Y)).ι_fromNormalization ⟨U, hU⟩

omit [LocallyOfFiniteType q] in
theorem exists_affine_mem (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U), (U : Set Y).Nonempty ∧
      (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z ∈ U := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (x := (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z) (U := ⊤) trivial
  exact ⟨U, hU, ⟨_, hzU⟩, hzU⟩

include q in
theorem isIntegrallyClosed_stalk (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    IsIntegrallyClosed ((Y.fromSpecStalk (genericPoint Y)).normalization.presheaf.stalk z) := by
  obtain ⟨U, hU, hUne, hzU⟩ := exists_affine_mem (Y := Y) z
  obtain ⟨cU, hcUopen, hrange, -⟩ := chart (Y := Y) U hU
  have hfacts := chart_facts q U hU hUne
  obtain ⟨-, -, hdom, hic⟩ := hfacts
  let : Algebra Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  have hz : z ∈ Set.range cU.base := by rw [← hrange]; exact hzU
  obtain ⟨t, rfl⟩ := hz
  let e := asIso (cU.stalkMap t)
  have h1 := isIntegrallyClosed_stalk_Spec _ t
  exact IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv

include q in
theorem finite_algebraMap_chart (U : Y.Opens) (hU : IsAffineOpen U) :
    let : Algebra Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
      ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))).Finite := by
  intro sectionAlgebra
  by_cases hUne : (U : Set Y).Nonempty
  · have hfacts := chart_facts q U hU hUne
    obtain ⟨-, hfin, -, -⟩ := hfacts
    rw [RingHom.Finite]
    convert hfin
  · have hbot : U = ⊥ := by
      ext1
      exact Set.not_nonempty_iff_eq_empty.mp hUne
    have : Subsingleton Γ(Y, U) := subsingleton_sections_of_eq_bot Y hbot
    rw [RingHom.Finite]
    have : Subsingleton (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := Module.subsingleton Γ(Y, U) _
    exact Module.Finite.of_finite

include q in
theorem isFinite_fromNormalization :
    IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  refine ⟨fun U hU => ?_⟩
  let : Algebra Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  rw [(Y.fromSpecStalk (genericPoint Y)).fromNormalization_app hU]
  have hfin := finite_algebraMap_chart q U hU
  have hiso : ((Y.fromSpecStalk (genericPoint Y)).normalizationObjIso hU).inv.hom.Finite :=
    RingHom.Finite.of_surjective _
      ((Y.fromSpecStalk (genericPoint Y)).normalizationObjIso
        hU).symm.commRingCatIsoToRingEquiv.surjective
  exact hiso.comp hfin

omit [LocallyOfFiniteType q] in
theorem surjective_fromNormalization :
    Function.Surjective (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base := by
  intro y
  have hcl : IsClosed (Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base) :=
    (Y.fromSpecStalk (genericPoint Y)).fromNormalization.isClosedMap.isClosed_range
  have hη : genericPoint Y ∈
      Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base := by
    let η : Spec (Y.presheaf.stalk (genericPoint Y)) := IsLocalRing.closedPoint _
    refine ⟨(Y.fromSpecStalk (genericPoint Y)).toNormalization η, ?_⟩
    change ((Y.fromSpecStalk (genericPoint Y)).toNormalization ≫
      (Y.fromSpecStalk (genericPoint Y)).fromNormalization) η = genericPoint Y
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  have hgen : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
  have hdense : Dense (Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base) := by
    rw [dense_iff_closure_eq, ← Set.univ_subset_iff, ← hgen]
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
  have : Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base = Set.univ := by
    rw [← hcl.closure_eq, hdense.closure_eq]
  obtain ⟨z, hz⟩ := (Set.eq_univ_iff_forall.mp this) y
  exact ⟨z, hz⟩

include q in
theorem height_comap_chart (U : Y.Opens) (hU : IsAffineOpen U) (hUne : (U : Set Y).Nonempty)
    (t : letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
      Spec (CommRingCat.of (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))) :
    let : Algebra Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
      ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    t.asIdeal.height = (t.asIdeal.comap (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))).height := by
  intro algL
  have hfacts := chart_facts q U hU hUne
  obtain ⟨hfr, hfin, hdom, -⟩ := hfacts
  have : Nonempty U := by obtain ⟨y, hy⟩ := hUne; exact ⟨⟨y, hy⟩⟩
  let : Algebra k Γ(Y, U) := q.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(Y, U) := chart_finiteType q hU
  let algAbar : Algebra k (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) :=
    ((algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))).comp
        (algebraMap k Γ(Y, U))).toAlgebra
  have : IsScalarTower k Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab => ?_
    have := congrArg (fun x : integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) =>
        (x : Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))
      hab
    exact @IsFractionRing.injective _ _ _ _ _ hfr a b this
  have : t.asIdeal.IsPrime := t.2
  exact height_eq_height_comap k _

include q in
theorem ringKrullDim_stalk_eq (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    ringKrullDim ((Y.fromSpecStalk (genericPoint Y)).normalization.presheaf.stalk z) =
      ringKrullDim
        (Y.presheaf.stalk ((Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z)) := by
  obtain ⟨U, hU, hUne, hzU⟩ := exists_affine_mem (Y := Y) z
  obtain ⟨cU, hcUopen, hrange, hcomp⟩ := chart (Y := Y) U hU
  let : Algebra Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  have hz : z ∈ Set.range cU.base := by rw [← hrange]; exact hzU
  obtain ⟨t, rfl⟩ := hz
  let e := asIso (cU.stalkMap t)
  rw [ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv]
  refine (ringKrullDim_stalk_Spec _ t).trans ?_
  have hνt : (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base (cU.base t) =
      hU.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))))).base t) := by
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]
  have hmem := hνt ▸ hzU
  have hstep : ringKrullDim (Y.presheaf.stalk
      ((Y.fromSpecStalk (genericPoint Y)).fromNormalization.base (cU.base t))) =
      ringKrullDim (Y.presheaf.stalk (hU.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap
        Γ(Y, U) (integralClosure Γ(Y, U) Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))))).base t))) := by
    rw [hνt]
  rw [hstep, ringKrullDim_stalk_eq_height hU _ hmem,
    primeIdealOf_fromSpec hU _ hmem, Spec.map_apply,
    height_comap_chart q U hU hUne t]
  rfl

include q in
theorem isIso_morphismRestrict_fromNormalization (W : Y.Opens)
    (hW : ∀ z ∈ W, IsIntegrallyClosed (Y.presheaf.stalk z)) :
    IsIso ((Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W) := by
  suffices h : ∀ V : (W : Scheme.{u}).affineOpens,
      IsIso (((Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W) ∣_
        (V : (W : Scheme.{u}).Opens)) by
    have := (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (f := (Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W)
      (fun V : (W : Scheme.{u}).affineOpens => (V : (W : Scheme.{u}).Opens))
      (iSup_affineOpens_eq_top _)).mpr (fun V => (MorphismProperty.isomorphisms.iff _).mpr (h V))
    exact (MorphismProperty.isomorphisms.iff _).mp this
  intro V
  rw [← MorphismProperty.isomorphisms.iff,
    (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict (Y.fromSpecStalk (genericPoint Y)).fromNormalization W V),
    MorphismProperty.isomorphisms.iff]
  have hU' : IsAffineOpen (W.ι ''ᵁ (V : (W : Scheme.{u}).Opens)) := V.2.image_of_isOpenImmersion W.ι
  have hU'W : W.ι ''ᵁ (V : (W : Scheme.{u}).Opens) ≤ W := Scheme.Opens.ι_image_le _ _
  generalize W.ι ''ᵁ (V : (W : Scheme.{u}).Opens) = U' at hU' hU'W
  by_cases hU'ne : (U' : Set Y).Nonempty
  · obtain ⟨cU, hcUopen, hrange, hcomp⟩ := chart (Y := Y) U' hU'
    have hfacts := chart_facts q U' hU' hU'ne
    obtain ⟨hfr, -, -, -⟩ := hfacts
    let : Algebra Γ(Y, U')
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U') :=
      ((Y.fromSpecStalk (genericPoint Y)).app U').hom.toAlgebra
    have : Nonempty U' := by obtain ⟨y, hy⟩ := hU'ne; exact ⟨⟨y, hy⟩⟩
    have : IsIntegrallyClosed Γ(Y, U') := by
      refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
      let P : Spec Γ(Y, U') := ⟨p, hp.isPrime⟩
      have hmem : hU'.fromSpec.base P ∈ U' := by
        have : hU'.fromSpec.base P ∈ Set.range hU'.fromSpec.base := ⟨P, rfl⟩
        rwa [IsAffineOpen.range_fromSpec] at this
      exact isIntegrallyClosed_localization_of_stalk hU' P hmem (hW _ (hU'W hmem))
    have hbij : Function.Bijective (algebraMap Γ(Y, U') (integralClosure Γ(Y, U')
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U'))) :=
      bijective_algebraMap_integralClosure
    have : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, U') (integralClosure Γ(Y, U')
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U')))) :=
      (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
    exact isIso_morphismRestrict_of_chart _ hU' cU hrange (CommRingCat.ofHom _) hcomp
  · have hempty : (U' : Set Y) = ∅ := Set.not_nonempty_iff_eq_empty.mp hU'ne
    have : IsEmpty (U' : Scheme.{u}) := ⟨fun x => by
      have hx : (x.1 : Y) ∈ (U' : Set Y) := x.2
      rw [hempty] at hx
      exact hx⟩
    infer_instance

include q in
theorem main :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) :=
  ⟨(Y.fromSpecStalk (genericPoint Y)).normalization,
    (Y.fromSpecStalk (genericPoint Y)).fromNormalization,
    inferInstance, isIntegrallyClosed_stalk q, isFinite_fromNormalization q,
    surjective_fromNormalization (Y := Y), ringKrullDim_stalk_eq q,
    isIso_morphismRestrict_fromNormalization q⟩

end Main

end AlgebraicGeometry.NormalizationOfVariety

end VarietyNormalization
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.VarietyNormalization
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
theorem AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
    (k : Type u) [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [LocallyOfFiniteType q] :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) :=
  AbelianVarieties.NOSProofs.VarietyNormalization.AlgebraicGeometry.NormalizationOfVariety.main q
end
end

end Src_DotTwoChevalleyPort002

section Src_DotTwoChevalleyPort024

section ProofImplementation

open Polynomial
open scoped IntermediateField

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel

universe u v w

namespace P2mHypModel

section SepPow

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem exists_isSeparable_pow (q : ℕ) [ExpChar F q] {t : E} (ht : IsIntegral F t) :
    ∃ n : ℕ, IsSeparable F (t ^ q ^ n) := by
  obtain ⟨g, hgsep, n, hg⟩ := (minpoly.irreducible ht).hasSeparableContraction q
  refine ⟨n, ?_⟩
  have h0 : Polynomial.aeval (t ^ q ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval (q ^ n), hg, minpoly.aeval]
  have hne : g ≠ 0 := hgsep.ne_zero
  exact (hgsep.of_dvd (minpoly.dvd F _ h0))

theorem isSeparable_pow_add (q : ℕ) [ExpChar F q] {t : E} {n : ℕ} (h : IsSeparable F (t ^ q ^ n))
  (m : ℕ) :
    IsSeparable F (t ^ q ^ (n + m)) := by
  have : t ^ q ^ (n + m) = (t ^ q ^ n) ^ q ^ m := by rw [← pow_mul, ← pow_add]
  rw [this]
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F E).2 h
  exact IntermediateField.isSeparable_of_mem_isSeparable F E
    (pow_mem (IntermediateField.mem_adjoin_simple_self F (t ^ q ^ n)) (q ^ m))

end SepPow

section FracRange

variable {k R L K : Type*} [Field k] [CommRing R] [IsDomain R] [Field L] [Field K]
  [Algebra k R] [Algebra R L] [Algebra k L] [IsScalarTower k R L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [IsScalarTower R K L]

omit [IsDomain R] in
theorem coe_adjoin_range_eq_range :
    (IntermediateField.adjoin k (Set.range (algebraMap R L)) : Set L) = Set.range (algebraMap K L)
      := by
  apply le_antisymm
  · let S : IntermediateField k L := (algebraMap K L).fieldRange.toIntermediateField (by
      intro a
      refine ⟨algebraMap R K (algebraMap k R a), ?_⟩
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    have h : IntermediateField.adjoin k (Set.range (algebraMap R L)) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      exact ⟨algebraMap R K r, (IsScalarTower.algebraMap_apply R K L r).symm⟩
    intro x hx
    exact h hx
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k
      _ ⟨b, rfl⟩)
omit [IsDomain R] in
theorem forall_isSeparable_mem_range
    (hgi : ∀ θ : L, IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R L))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R L))) :
    ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range := by
  have hset := coe_adjoin_range_eq_range (k := k) (R := R) (L := L) (K := K)
  let K' := IntermediateField.adjoin k (Set.range (algebraMap R L))
  have hmemK' : ∀ x : K, algebraMap K L x ∈ K' := by
    intro x
    change algebraMap K L x ∈ (K' : Set L)
    rw [hset]
    exact ⟨x, rfl⟩
  let f : K →+* K' := (algebraMap K L).codRestrict K' hmemK'
  have hfbij : Function.Bijective f := by
    refine ⟨fun a b hab => (algebraMap K L).injective (congrArg Subtype.val hab), ?_⟩
    rintro ⟨y, hy⟩
    have hy' : y ∈ (K' : Set L) := hy
    rw [hset] at hy'
    obtain ⟨x, rfl⟩ := hy'
    exact ⟨x, rfl⟩
  let e : K ≃+* K' := RingEquiv.ofBijective f hfbij
  have he : (algebraMap K' L).comp (e : K →+* K') = (RingEquiv.refl L : L →+* L).comp (algebraMap K
    L) := by
    ext x; rfl
  intro θ hθ
  have h1 : IsSeparable K' ((RingEquiv.refl L) θ) := IsSeparable.of_equiv_equiv e (RingEquiv.refl
    L) he hθ
  have h2 : θ ∈ K' := hgi θ h1
  have h3 : θ ∈ (K' : Set L) := h2
  rw [hset] at h3
  exact h3

end FracRange

section Denom

theorem exists_ne_zero_map_eq_C_mul {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {d : ℕ} (p : MvPolynomial (Fin d) K) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∃ p₀ : MvPolynomial (Fin d) R,
      MvPolynomial.map (algebraMap R K) p₀ = MvPolynomial.C (algebraMap R K ρ) * p := by
  classical
  let : Algebra (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) :=
    MvPolynomial.algebraMvPolynomial
  have hloc := MvPolynomial.isLocalization (σ := Fin d) (nonZeroDivisors R) K
  obtain ⟨⟨p₀, s⟩, hps⟩ := IsLocalization.surj ((nonZeroDivisors R).map (MvPolynomial.C : R →+*
    MvPolynomial (Fin d) R)) p
  obtain ⟨ρ, hρ, hρs⟩ := (Submonoid.mem_map).mp s.2
  refine ⟨ρ, nonZeroDivisors.ne_zero hρ, p₀, ?_⟩
  have hps' : p * MvPolynomial.map (algebraMap R K) (s : MvPolynomial (Fin d) R) =
      MvPolynomial.map (algebraMap R K) p₀ := hps
  rw [← hps', ← hρs, MvPolynomial.map_C, mul_comm]

end Denom

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]

omit [Algebra.FiniteType k R] in
set_option maxHeartbeats 800000 in
theorem main
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R))
      (g : MvPolynomial (Fin d) R),
      AlgebraicIndependent R z ∧ F.Monic ∧
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w = 0 ∧
      Irreducible (F.map (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))))) ∧
      g ≠ 0 ∧
      (∀ c : C, ∃ m M : ℕ, 0 < M ∧
        ((MvPolynomial.aeval z g) ^ m * c) ^ M ∈ Algebra.adjoin R (insert w (Set.range z))) ∧
      (∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) := by
  classical
  let K := FractionRing R
  let L := FractionRing C
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply k C L, IsScalarTower.algebraMap_apply k R C,
      ← IsScalarTower.algebraMap_apply R C L])
  have hCL : Function.Injective (algebraMap C L) := IsFractionRing.injective C L
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range :=
    forall_isSeparable_mem_range (k := k) (R := R) (L := L) (K := K) hgi
  obtain ⟨r, hr, d, z, hz, hint⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType (R := R)
      (C := C)
  let x : Fin d → L := fun i => algebraMap C L (z i)
  have hxR : AlgebraicIndependent R x := by
    change Function.Injective (MvPolynomial.aeval x)
    have : (MvPolynomial.aeval x : MvPolynomial (Fin d) R →ₐ[R] L) =
        (IsScalarTower.toAlgHom R C L).comp (MvPolynomial.aeval z) := by
      rw [MvPolynomial.comp_aeval]; rfl
    rw [this, AlgHom.coe_comp]
    exact hCL.comp hz
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic (R := R) (S := K) (nonZeroDivisors R)
  have hx : AlgebraicIndependent K x := hxR.extendScalars K
  let φ : MvPolynomial (Fin d) K →+* L := (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K]
    L).toRingHom
  have hφinj : Function.Injective φ := hx
  have hφmap : ∀ q : MvPolynomial (Fin d) R,
      φ (MvPolynomial.map (algebraMap R K) q) = algebraMap C L (MvPolynomial.aeval z q) := by
    intro q
    change MvPolynomial.aeval x (MvPolynomial.map (algebraMap R K) q) = _
    rw [MvPolynomial.aeval_map_algebraMap]
    change MvPolynomial.aeval (fun i => (IsScalarTower.toAlgHom R C L) (z i)) q = _
    rw [← MvPolynomial.comp_aeval_apply]
    rfl
  have hφC : ∀ a : K, φ (MvPolynomial.C a) = algebraMap K L a := fun a =>
    (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).commutes a
  let algPL : Algebra (MvPolynomial (Fin d) K) L := φ.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin d) K) L := IsScalarTower.of_algebraMap_eq (fun a =>
    (hφC a).symm)
  let ψ₀ : FractionRing (MvPolynomial (Fin d) K) →+* L := IsFractionRing.lift hφinj
  let algML : Algebra (FractionRing (MvPolynomial (Fin d) K)) L := ψ₀.toAlgebra
  have hψ₀ : ∀ p, ψ₀ (algebraMap (MvPolynomial (Fin d) K) _ p) = φ p := fun p =>
    IsFractionRing.lift_algebraMap hφinj p
  have : IsScalarTower (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) L :=
    IsScalarTower.of_algebraMap_eq (fun p => (hψ₀ p).symm)
  have : IsScalarTower K (FractionRing (MvPolynomial (Fin d) K)) L :=
    IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin
      d) K)),
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) K)]
    exact (hφC a).symm)
  have hrL : algebraMap R L r ≠ 0 := (map_ne_zero_iff _ (hCL.comp
    (FaithfulSMul.algebraMap_injective R C) :
    Function.Injective ((algebraMap C L).comp (algebraMap R C)))).mpr hr
  have hRL : ∀ ρ : R, algebraMap R L ρ = φ (MvPolynomial.C (algebraMap R K ρ)) := by
    intro ρ; rw [hφC, ← IsScalarTower.algebraMap_apply]
  have hrangeA : ∀ a ∈ Algebra.adjoin R (Set.range z), algebraMap C L a ∈ φ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨i, rfl⟩ := hc
      exact ⟨MvPolynomial.X i, by simp [φ, x]⟩
    | algebraMap ρ =>
      exact ⟨MvPolynomial.C (algebraMap R K ρ), by rw [← hRL, IsScalarTower.algebraMap_apply R C L]⟩
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hintC : ∀ c : C, IsIntegral (MvPolynomial (Fin d) K) (algebraMap C L c) := by
    intro c
    obtain ⟨n₀, P₁, hP₁m, hP₁⟩ := hint c
    let P₂ : Polynomial L := P₁.map ((algebraMap C L).comp (algebraMap (Algebra.adjoin R (Set.range
      z)) C))
    have hP₂m : P₂.Monic := hP₁m.map _
    have hP₂ : P₂.eval (algebraMap C L (r ^ n₀ • c)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP₁, map_zero]
    have hlift : P₂ ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro t
      rw [Polynomial.coeff_map, RingHom.comp_apply]
      obtain ⟨s, hs⟩ := hrangeA _ (P₁.coeff t).2
      exact ⟨s, hs⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₂m
    have hint1 : IsIntegral (MvPolynomial (Fin d) K) (algebraMap C L (r ^ n₀ • c)) := by
      refine ⟨Q, hQm, ?_⟩
      change Polynomial.eval₂ φ _ Q = 0
      rw [Polynomial.eval₂_eq_eval_map, hQ]
      exact hP₂
    have heq : algebraMap C L c =
        algebraMap (MvPolynomial (Fin d) K) L (MvPolynomial.C ((algebraMap R K r)⁻¹ ^ n₀)) *
          algebraMap C L (r ^ n₀ • c) := by
      change _ = φ _ * _
      rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply R C L, hRL, ←
        map_pow, ← mul_assoc,
        ← map_mul, ← MvPolynomial.C_mul, map_pow, ← mul_pow,
        inv_mul_cancel₀ ((map_ne_zero_iff _ hRK).mpr hr), one_pow, MvPolynomial.C_1, map_one,
          one_mul]
    rw [heq]
    exact isIntegral_algebraMap.mul hint1
  have hintM : ∀ c : C, IsIntegral (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L c) :=
    fun c =>
    (hintC c).tower_top
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have hqK : ExpChar K q := hq
  have hqM : ExpChar (FractionRing (MvPolynomial (Fin d) K)) q :=
    expChar_of_injective_algebraMap (algebraMap K _).injective q
  have hqL : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
  have hqC : ExpChar C q := by
    exact (algebraMap C L).expChar hCL q
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := C)
  have hex : ∀ c : C, ∃ n : ℕ, IsSeparable (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L
    c ^ q ^ n) :=
    fun c => exists_isSeparable_pow q (hintM c)
  choose nsep hnsep using hex
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ c ∈ s, nsep c ≤ e := ⟨s.sup nsep, fun c hc => Finset.le_sup hc⟩
  have hsepgen : ∀ c ∈ s, IsSeparable (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L c ^ q
    ^ e) := by
    intro c hc
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (he c hc)
    rw [hm]
    exact isSeparable_pow_add q (hnsep c) m
  let T : Set L := (fun c : C => algebraMap C L c ^ q ^ e) '' (s : Set C)
  let L₁ : IntermediateField (FractionRing (MvPolynomial (Fin d) K)) L := IntermediateField.adjoin
    _ T
  have hTint : ∀ t ∈ T, IsIntegral (FractionRing (MvPolynomial (Fin d) K)) t := by
    rintro _ ⟨c, -, rfl⟩; exact (hintM c).pow _
  have hL₁sep : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) K)) L₁ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ L).2
      (by rintro _ ⟨c, hc, rfl⟩; exact hsepgen c hc)
  have hL₁fin : FiniteDimensional (FractionRing (MvPolynomial (Fin d) K)) L₁ :=
    IntermediateField.finiteDimensional_adjoin hTint
  have hML : ∀ p : MvPolynomial (Fin d) K,
      algebraMap (FractionRing (MvPolynomial (Fin d) K)) L (algebraMap _ _ p) = φ p := hψ₀
  have hmemL₁ : ∀ c : C, algebraMap C L c ^ q ^ e ∈ L₁ := by
    let S₁ : Subalgebra R C :=
      { carrier := {c | algebraMap C L c ^ q ^ e ∈ L₁}, add_mem' := fun {a b} ha hb => by
          change algebraMap C L (a + b) ^ q ^ e ∈ L₁
          rw [map_add, add_pow_expChar_pow]; exact add_mem ha hb
        mul_mem' := fun {a b} ha hb => by
          change algebraMap C L (a * b) ^ q ^ e ∈ L₁
          rw [map_mul, mul_pow]; exact mul_mem ha hb
        algebraMap_mem' := fun ρ => by
          change algebraMap C L (algebraMap R C ρ) ^ q ^ e ∈ L₁
          rw [← IsScalarTower.algebraMap_apply R C L, hRL, ← hML]
          exact pow_mem (IntermediateField.algebraMap_mem L₁ _) _ }
    have hsS : Algebra.adjoin R (s : Set C) ≤ S₁ := Algebra.adjoin_le (fun c hc =>
      show algebraMap C L c ^ q ^ e ∈ L₁ from IntermediateField.subset_adjoin _ _ ⟨c, hc, rfl⟩)
    intro c
    exact hsS (by rw [hs]; exact Algebra.mem_top)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing (MvPolynomial (Fin d) K)) L₁
  have hL₁α : (FractionRing (MvPolynomial (Fin d) K))⟮(α : L)⟯ = L₁ := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have hden : ∀ t ∈ Algebra.adjoin (FractionRing (MvPolynomial (Fin d) K)) T,
      ∃ m : FractionRing (MvPolynomial (Fin d) K), m ≠ 0 ∧
        algebraMap _ L m ∈ (algebraMap C L).range ∧ algebraMap _ L m * t ∈ (algebraMap C L).range
          := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      obtain ⟨c, -, rfl⟩ := ht
      exact ⟨1, one_ne_zero, ⟨1,
        by rw [map_one, map_one]⟩, ⟨c ^ q ^ e, by rw [map_one, one_mul, map_pow]⟩⟩
    | algebraMap μ =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) K) μ
      obtain ⟨ρa, hρa, a₀, ha₀⟩ := exists_ne_zero_map_eq_C_mul (R := R) (K := K) a
      obtain ⟨ρb, hρb, b₀, hb₀⟩ := exists_ne_zero_map_eq_C_mul (R := R) (K := K) b
      have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨algebraMap _ _ (MvPolynomial.C (algebraMap R K ρb) * b * MvPolynomial.C (algebraMap R
        K ρa)), ?_, ?_, ?_⟩
      · rw [map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) K) _)]
        exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr
          ((map_ne_zero_iff _ hRK).mpr hρb)) hb') ((map_ne_zero_iff _ (MvPolynomial.C_injective _
            _)).mpr
          ((map_ne_zero_iff _ hRK).mpr hρa))
      · refine ⟨MvPolynomial.aeval z b₀ * algebraMap R C ρa, ?_⟩
        rw [hML, ← hb₀, map_mul, map_mul, hφmap, ← hRL, IsScalarTower.algebraMap_apply R C L]
      · refine ⟨algebraMap R C ρb * MvPolynomial.aeval z a₀, ?_⟩
        have hbM : algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) b ≠
          0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) K) _)).mpr hb'
        have h1 : algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
              (MvPolynomial.C (algebraMap R K ρb) * b * MvPolynomial.C (algebraMap R K ρa)) *
            (algebraMap _ _ a / algebraMap _ _ b) =
            algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
              (MvPolynomial.C (algebraMap R K ρb) * (MvPolynomial.C (algebraMap R K ρa) * a)) := by
          rw [map_mul, map_mul, map_mul, map_mul, div_eq_mul_inv]
          have hring : ∀ X Y Z Bi B' : FractionRing (MvPolynomial (Fin d) K),
              X * B' * Y * (Z * Bi) = X * (Y * Z) * (B' * Bi) := by intros; ring
          rw [hring, mul_inv_cancel₀ hbM, mul_one]
        symm
        rw [← map_mul, h1, hML, ← ha₀, map_mul, hφmap, ← hRL, IsScalarTower.algebraMap_apply R C L,
          ← map_mul]
    | add a b _ _ ha hb =>
      obtain ⟨m₁, hm₁, ⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩⟩ := ha
      obtain ⟨m₂, hm₂, ⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩ := hb
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ⟨c₁ * c₂, by rw [map_mul, map_mul, hc₁, hc₂]⟩,
        ⟨c₂ * d₁ + c₁ * d₂, ?_⟩⟩
      rw [map_add (algebraMap C L), map_mul (algebraMap C L), map_mul (algebraMap C L), hc₁, hc₂,
        hd₁, hd₂, map_mul]
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨m₁, hm₁, ⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩⟩ := ha
      obtain ⟨m₂, hm₂, ⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩ := hb
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ⟨c₁ * c₂,
        by rw [map_mul, map_mul, hc₁, hc₂]⟩, ⟨d₁ * d₂, ?_⟩⟩
      rw [map_mul (algebraMap C L), hd₁, hd₂, map_mul]
      ring
  have hadj_mul : ∀ (m : FractionRing (MvPolynomial (Fin d) K)) (_ : m ≠ 0) (t : L),
      (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap _ L m * t⟯ = (FractionRing (MvPolynomial
        (Fin d) K))⟮t⟯ := by
    intro m hm t
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (IntermediateField.algebraMap_mem _ m)
        (IntermediateField.mem_adjoin_simple_self _ t)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h1 : algebraMap _ L m * t ∈ (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap _ L m *
        t⟯ :=
        IntermediateField.mem_adjoin_simple_self _ _
      have h2 : algebraMap _ L m⁻¹ * (algebraMap _ L m * t) ∈ (FractionRing (MvPolynomial (Fin d)
        K))⟮algebraMap _ L m * t⟯ :=
        mul_mem (IntermediateField.algebraMap_mem _ _) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul] at h2
  have hα₀ : (α : L) ∈ Algebra.adjoin (FractionRing (MvPolynomial (Fin d) K)) T := by
    have h1 : (α : L) ∈ L₁ := α.2
    rwa [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun t ht => (hTint t ht).isAlgebraic)]
        at h1
  obtain ⟨m, hm0, -, ⟨w₀, hw₀⟩⟩ := hden _ hα₀
  have hyL₁ : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w₀⟯ = L₁ := by
    rw [hw₀, hadj_mul m hm0, hL₁α]
  let F₀ : Polynomial (MvPolynomial (Fin d) K) := minpoly (MvPolynomial (Fin d) K) (algebraMap C L
    w₀)
  have hF₀m : F₀.Monic := minpoly.monic (hintC w₀)
  have hF₀y : F₀.eval₂ φ (algebraMap C L w₀) = 0 := by
    have := minpoly.aeval (MvPolynomial (Fin d) K) (algebraMap C L w₀)
    rwa [Polynomial.aeval_def] at this
  have hcoef : ∀ j : ℕ, ∃ ρ : R, ρ ≠ 0 ∧ ∃ p₀ : MvPolynomial (Fin d) R,
      MvPolynomial.map (algebraMap R K) p₀ = MvPolynomial.C (algebraMap R K ρ) * F₀.coeff j := fun
        j =>
    exists_ne_zero_map_eq_C_mul (R := R) (K := K) (F₀.coeff j)
  choose ρj hρj p₀j hp₀j using hcoef
  let ρ : R := ∏ j ∈ Finset.range F₀.natDegree, ρj j
  have hρ : ρ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hρj j)
  let F₁ : Polynomial (MvPolynomial (Fin d) K) := F₀.scaleRoots (MvPolynomial.C (algebraMap R K ρ))
  have hF₁m : F₁.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hF₀m
  have hF₁lifts : F₁ ∈ Polynomial.lifts (MvPolynomial.map (algebraMap R K) :
      MvPolynomial (Fin d) R →+* MvPolynomial (Fin d) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    change F₁.coeff j ∈ Set.range (MvPolynomial.map (algebraMap R K))
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j F₀.natDegree with hj | hj | hj
    · obtain ⟨t, ht⟩ : ∃ t, F₀.natDegree - j = t + 1 := ⟨F₀.natDegree - j - 1, by omega⟩
      have hdvd : ρj j ∣ ρ := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
      obtain ⟨σ, hσ⟩ := hdvd
      refine ⟨p₀j j * MvPolynomial.C σ * MvPolynomial.C ρ ^ t, ?_⟩
      rw [map_mul, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_C, hp₀j, ht, pow_succ,
        hσ, map_mul,
        MvPolynomial.C_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, hj, Nat.sub_self, pow_zero, mul_one]
      exact (hF₀m.coeff_natDegree).symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hj, zero_mul]
  obtain ⟨F, hFmap, -, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic hF₁lifts hF₁m
  let w : C := ρ • w₀
  have hw : algebraMap C L w = φ (MvPolynomial.C (algebraMap R K ρ)) * algebraMap C L w₀ := by
    change algebraMap C L (ρ • w₀) = _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hRL]
  have hF₁y : F₁.eval₂ φ (algebraMap C L w) = 0 := by
    rw [hw]; exact Polynomial.scaleRoots_eval₂_eq_zero φ hF₀y
  have hφcomp : φ.comp (MvPolynomial.map (algebraMap R K)) =
      (algebraMap C L).comp (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom :=
    RingHom.ext fun q => hφmap q
  have hFroot : F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w = 0 :=
    by
    apply hCL
    rw [Polynomial.hom_eval₂, ← hφcomp, ← Polynomial.eval₂_map, hFmap, hF₁y, map_zero]
  have hwL₁ : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯ = L₁ := by
    rw [hw, ← hML, hadj_mul _ ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d)
      K) _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr ((map_ne_zero_iff _ hRK).mpr hρ))) _,
        hyL₁]
  have : IsGCDMonoid (MvPolynomial (Fin d) K) := ⟨UniqueFactorizationMonoid.toGCDMonoid _⟩
  have : IsIntegrallyClosed (MvPolynomial (Fin d) K) := GCDMonoid.toIsIntegrallyClosed
  have hdeg : (minpoly (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L w)).natDegree =
      (F₁.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d)
        K)))).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial (Fin d) K)
      _),
      Polynomial.natDegree_scaleRoots, ← IntermediateField.adjoin.finrank (hintM w), hwL₁, ← hyL₁,
      IntermediateField.adjoin.finrank (hintM w₀),
      minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing (MvPolynomial (Fin d) K)) (hintC
        w₀),
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial (Fin d) K)
        _)]
  have hmineq : minpoly (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L w) =
      F₁.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hintM w)) (hF₁m.map _)
    · apply minpoly.dvd
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
      exact hF₁y
    · exact hdeg.ge
  have hF₁irr : Irreducible (F₁.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing
    (MvPolynomial (Fin d) K)))) := by
    rw [← hmineq]; exact minpoly.irreducible (hintM w)
  have hF₁sep : (F₁.map (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d)
    K)))).Separable := by
    rw [← hmineq]
    exact IntermediateField.isSeparable_of_mem_isSeparable _ L (L := L₁)
      (by rw [← hwL₁]; exact IntermediateField.mem_adjoin_simple_self _ _)
  have hF₁abs :=
    Polynomial.irreducible_map_map_algebraicClosure_of_separable_of_forall_isSeparable_mem_range
    hsc x hx (algebraMap C L w) F₁ hF₁m hF₁irr hF₁sep hF₁y
  have hFabs : Irreducible (F.map (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing
    R))))) := by
    have : MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) =
        (MvPolynomial.map (algebraMap K (AlgebraicClosure K))).comp
          (MvPolynomial.map (σ := Fin d) (algebraMap R K)) := by
      apply RingHom.ext; intro q
      rw [RingHom.comp_apply, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [this, ← Polynomial.map_map, hFmap]
    exact hF₁abs
  have hwsep : IsSeparable (FractionRing (MvPolynomial (Fin d) K)) (algebraMap C L w) :=
    IntermediateField.isSeparable_of_mem_isSeparable _ L (L := L₁)
      (by rw [← hwL₁]; exact IntermediateField.mem_adjoin_simple_self _ _)
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) K)) (FractionRing (MvPolynomial
    (Fin d) K))⟮algebraMap C L w⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ L).2 hwsep
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin d) K)) (FractionRing (MvPolynomial (Fin
    d) K))⟮algebraMap C L w⟯ :=
    IntermediateField.adjoin.finiteDimensional (hintM w)
  have : IsScalarTower (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
    (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯ :=
    IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext (IsScalarTower.algebraMap_apply _ _ L p))
  have : IsScalarTower (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap
    C L w⟯ L := IsScalarTower.of_algebraMap_eq (fun p => rfl)
  have hintKy : ∀ t : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯, IsIntegral
    (MvPolynomial (Fin d) K) (t : L) → IsIntegral (MvPolynomial (Fin d) K) t := by
    intro t ht
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (MvPolynomial (Fin d) K) (FractionRing
      (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯ L) Subtype.val_injective).mp ht
  obtain ⟨B, hBgen⟩ : ∃ B : PowerBasis (FractionRing (MvPolynomial (Fin d) K)) (FractionRing
    (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯, (B.gen : L) = algebraMap C L w :=
    ⟨IntermediateField.adjoin.powerBasis (hintM w), by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]⟩
  have hBint : IsIntegral (MvPolynomial (Fin d) K) B.gen := hintKy _ (by rw [hBgen]; exact hintC w)
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : FractionRing (MvPolynomial (Fin d) K), Algebra.discr _ B.basis = Δ :=
    ⟨_, rfl⟩
  have hΔ0 : Δ ≠ 0 := by rw [← hΔdef]; exact Algebra.discr_not_zero_of_basis _ B.basis
  have hΔ : ∀ c : C, algebraMap _ L Δ * algebraMap C L c ^ q ^ e ∈
      Algebra.adjoin (MvPolynomial (Fin d) K) {algebraMap C L w} := by
    intro c
    have hmem : algebraMap C L c ^ q ^ e ∈ (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L
      w⟯ := by
      rw [hwL₁]; exact hmemL₁ c
    have hzint : IsIntegral (MvPolynomial (Fin d) K) (⟨_, hmem⟩ : (FractionRing (MvPolynomial (Fin
      d) K))⟮algebraMap C L w⟯) := hintKy _ ((hintC c).pow _)
    have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (K := FractionRing (MvPolynomial (Fin d) K))
      hBint hzint
    rw [hΔdef] at h1
    have h2 : ((IsScalarTower.toAlgHom (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d)
      K))⟮algebraMap C L w⟯ L) (Δ • (⟨_, hmem⟩ : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap
      C L w⟯))) ∈
        (Algebra.adjoin (MvPolynomial (Fin d) K) {B.gen}).map (IsScalarTower.toAlgHom (MvPolynomial
          (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯ L) :=
      Subalgebra.mem_map.mpr ⟨_, h1, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton] at h2
    have h3 : (IsScalarTower.toAlgHom (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d)
      K))⟮algebraMap C L w⟯ L) B.gen = algebraMap C L w := hBgen
    rw [h3] at h2
    have h4 : (IsScalarTower.toAlgHom (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d)
      K))⟮algebraMap C L w⟯ L) (Δ • (⟨_, hmem⟩ : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap
      C L w⟯)) =
        algebraMap _ L Δ * algebraMap C L c ^ q ^ e := by
      change ((Δ • (⟨_, hmem⟩ : (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯) :
        (FractionRing (MvPolynomial (Fin d) K))⟮algebraMap C L w⟯) : L) = _
      rw [IntermediateField.coe_smul, Algebra.smul_def]
    rwa [h4] at h2
  have hden2 : ∀ t ∈ Algebra.adjoin (MvPolynomial (Fin d) K) {algebraMap C L w},
      ∃ σ : R, σ ≠ 0 ∧ algebraMap R L σ * t ∈ (algebraMap C L) '' (Algebra.adjoin R (insert w
        (Set.range z))) := by
    have hzH : ∀ p₀ : MvPolynomial (Fin d) R, MvPolynomial.aeval z p₀ ∈ Algebra.adjoin R (insert w
      (Set.range z)) := by
      intro p₀
      have : MvPolynomial.aeval z p₀ ∈ Algebra.adjoin R (Set.range z) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p₀, rfl⟩
      exact Algebra.adjoin_mono (Set.subset_insert _ _) this
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨1, one_ne_zero, ⟨w, Algebra.subset_adjoin (Set.mem_insert _ _),
        by rw [map_one, one_mul]⟩⟩
    | algebraMap p =>
      obtain ⟨σ, hσ, p₀, hp₀⟩ := exists_ne_zero_map_eq_C_mul (R := R) (K := K) p
      refine ⟨σ, hσ, ⟨MvPolynomial.aeval z p₀, hzH p₀, ?_⟩⟩
      rw [← hφmap, hp₀, map_mul, ← hRL]; rfl
    | add a b _ _ ha hb =>
      obtain ⟨σ₁, hσ₁, ⟨h₁, hh₁, e₁⟩⟩ := ha
      obtain ⟨σ₂, hσ₂, ⟨h₂, hh₂, e₂⟩⟩ := hb
      refine ⟨σ₁ * σ₂, mul_ne_zero hσ₁ hσ₂, ⟨algebraMap R C σ₂ * h₁ + algebraMap R C σ₁ * h₂, add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hh₁) (mul_mem (Subalgebra.algebraMap_mem _
          _) hh₂), ?_⟩⟩
      rw [map_add, map_mul, map_mul, e₁, e₂, ← IsScalarTower.algebraMap_apply, ←
        IsScalarTower.algebraMap_apply,
        map_mul]
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨σ₁, hσ₁, ⟨h₁, hh₁, e₁⟩⟩ := ha
      obtain ⟨σ₂, hσ₂, ⟨h₂, hh₂, e₂⟩⟩ := hb
      refine ⟨σ₁ * σ₂, mul_ne_zero hσ₁ hσ₂, ⟨h₁ * h₂, mul_mem hh₁ hh₂, ?_⟩⟩
      rw [map_mul, e₁, e₂, map_mul]
      ring
  obtain ⟨aΔ, bΔ, hbΔ, hΔab⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) K) Δ
  have haΔ : aΔ ≠ 0 := by
    intro h; apply hΔ0; rw [← hΔab, h, map_zero, zero_div]
  have hΔ' : ∀ c : C, φ aΔ * algebraMap C L c ^ q ^ e ∈ Algebra.adjoin (MvPolynomial (Fin d) K)
    {algebraMap C L w} := by
    intro c
    have hbΔ' : algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) bΔ ≠ 0
      :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) K) _)).mpr
        (nonZeroDivisors.ne_zero hbΔ)
    have h1 : φ aΔ = φ bΔ * algebraMap _ L Δ := by
      rw [← hML, ← hML, ← map_mul, ← hΔab, mul_div_cancel₀ _ hbΔ']
    rw [h1, mul_assoc]
    exact mul_mem (Subalgebra.algebraMap_mem _ bΔ) (hΔ c)
  obtain ⟨ρa, hρa, a₀, ha₀⟩ := exists_ne_zero_map_eq_C_mul (R := R) (K := K) aΔ
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at ha₀
    rcases ha₀ with h' | h'
    · exact ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr ((map_ne_zero_iff _ hRK).mpr
        hρa)) h'
    · exact haΔ h'
  have hσc : ∀ c : C, ∃ σ : R, σ ≠ 0 ∧
      algebraMap R C σ * (MvPolynomial.aeval z a₀ * c ^ q ^ e) ∈ Algebra.adjoin R (insert w
        (Set.range z)) := by
    intro c
    obtain ⟨σ, hσ, ⟨h, hh, he⟩⟩ := hden2 _ (hΔ' c)
    refine ⟨σ, hσ, ?_⟩
    have : algebraMap R C σ * (MvPolynomial.aeval z a₀ * c ^ q ^ e) = algebraMap R C ρa * h := by
      apply hCL
      rw [map_mul, map_mul, map_mul, ← hφmap, ha₀, map_mul, he, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, ← hRL, map_pow]
      ring
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hh
  choose σc hσc0 hσc using hσc
  let g : MvPolynomial (Fin d) R := MvPolynomial.C (∏ c ∈ s, σc c) * a₀
  have hg0 : g ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr
    (Finset.prod_ne_zero_iff.mpr fun c _ => hσc0 c)) ha₀0
  have hgH : MvPolynomial.aeval z g ∈ Algebra.adjoin R (insert w (Set.range z)) := by
    have : MvPolynomial.aeval z g ∈ Algebra.adjoin R (Set.range z) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g, rfl⟩
    exact Algebra.adjoin_mono (Set.subset_insert _ _) this
  have hggen : ∀ c ∈ s, MvPolynomial.aeval z g * c ^ q ^ e ∈ Algebra.adjoin R (insert w (Set.range
    z)) := by
    intro c hc
    obtain ⟨τ, hτ⟩ : σc c ∣ ∏ c ∈ s, σc c := Finset.dvd_prod_of_mem _ hc
    have : MvPolynomial.aeval z g * c ^ q ^ e =
        algebraMap R C τ * (algebraMap R C (σc c) * (MvPolynomial.aeval z a₀ * c ^ q ^ e)) := by
      change MvPolynomial.aeval z (MvPolynomial.C _ * a₀) * _ = _
      rw [map_mul, MvPolynomial.algHom_C, hτ, map_mul]; ring
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hσc c)
  have hpos : 0 < q ^ e := Nat.pos_of_ne_zero (pow_ne_zero _ (expChar_pos K q).ne')
  have hrad : ∀ c : C, ∃ m M : ℕ, 0 < M ∧
      ((MvPolynomial.aeval z g) ^ m * c) ^ M ∈ Algebra.adjoin R (insert w (Set.range z)) := by
    let S₂ : Subalgebra R C :=
      { carrier := {c | ∃ m : ℕ,
          ((MvPolynomial.aeval z g) ^ m * c) ^ q ^ e ∈ Algebra.adjoin R (insert w (Set.range z))}, add_mem' := fun {a b} ha hb => by
          obtain ⟨m₁, h₁⟩ := ha
          obtain ⟨m₂, h₂⟩ := hb
          refine ⟨m₁ + m₂, ?_⟩
          have : ((MvPolynomial.aeval z g) ^ (m₁ + m₂) * (a + b)) ^ q ^ e =
              ((MvPolynomial.aeval z g) ^ m₂) ^ q ^ e * ((MvPolynomial.aeval z g) ^ m₁ * a) ^ q ^ e
                +
              ((MvPolynomial.aeval z g) ^ m₁) ^ q ^ e * ((MvPolynomial.aeval z g) ^ m₂ * b) ^ q ^ e
                := by
            rw [mul_add, add_pow_expChar_pow, ← mul_pow, ← mul_pow]; ring
          rw [this]
          exact add_mem (mul_mem (pow_mem (pow_mem hgH _) _) h₁) (mul_mem (pow_mem (pow_mem hgH _)
            _) h₂)
        mul_mem' := fun {a b} ha hb => by
          obtain ⟨m₁, h₁⟩ := ha
          obtain ⟨m₂, h₂⟩ := hb
          refine ⟨m₁ + m₂, ?_⟩
          have : ((MvPolynomial.aeval z g) ^ (m₁ + m₂) * (a * b)) ^ q ^ e =
              ((MvPolynomial.aeval z g) ^ m₁ * a) ^ q ^ e * ((MvPolynomial.aeval z g) ^ m₂ * b) ^ q
                ^ e := by
            rw [← mul_pow]; ring
          rw [this]; exact mul_mem h₁ h₂
        algebraMap_mem' := fun ρ' => ⟨0, by
          rw [pow_zero, one_mul]; exact pow_mem (Subalgebra.algebraMap_mem _ _) _⟩ }
    have hsS : Algebra.adjoin R (s : Set C) ≤ S₂ := Algebra.adjoin_le (fun c hc => ⟨1, by
      obtain ⟨t, ht⟩ : ∃ t, q ^ e = t + 1 := ⟨q ^ e - 1, by omega⟩
      have : ((MvPolynomial.aeval z g) ^ 1 * c) ^ q ^ e =
          (MvPolynomial.aeval z g) ^ t * (MvPolynomial.aeval z g * c ^ q ^ e) := by
        rw [pow_one, mul_pow, ht, pow_succ]; ring
      rw [this]
      exact mul_mem (pow_mem hgH _) (hggen c hc)⟩)
    intro c
    obtain ⟨m, hm⟩ := hsS (show c ∈ Algebra.adjoin R (s : Set C) by rw [hs]; exact Algebra.mem_top)
    exact ⟨m, q ^ e, hpos, hm⟩
  exact ⟨r, hr, d, z, w, F, g, hz, hFm, hFroot, hFabs, hg0, hrad, hint⟩

end Main

end P2mHypModel
end AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel

namespace Algebra

open AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel
universe u v w
open Polynomial
open scoped IntermediateField

theorem exists_monic_irreducible_map_algebraicClosure_hypersurfaceModel_of_forall_isSeparable
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R))
      (g : MvPolynomial (Fin d) R),
      AlgebraicIndependent R z ∧ F.Monic ∧
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w = 0 ∧
      Irreducible (F.map (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))))) ∧
      g ≠ 0 ∧
      (∀ c : C, ∃ m M : ℕ, 0 < M ∧
        ((MvPolynomial.aeval z g) ^ m * c) ^ M ∈ Algebra.adjoin R (insert w (Set.range z))) ∧
      (∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) :=
  P2mHypModel.main k hgi
end Algebra
end ProofImplementation

end Src_DotTwoChevalleyPort024

section Src_DotTwoNeronPort155

noncomputable local instance s4KPM155.{s4w} {A : Type s4w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{s4w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) : Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace AbelianVarieties
namespace NOSProofs
namespace AffineDifferentialSections
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace KaehlerSections

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

noncomputable abbrev pmap {W W' : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type
    u)) :
    (f.kaehlerPresheaf.obj (op W') : Type u) :=
  (f.kaehlerPresheaf.map (homOfLE i).op).hom w

noncomputable abbrev res {W' W : X.Opens} (i : W' ≤ W) (s : (Γ(f.kaehler, W) : Type u)) :
    (Γ(f.kaehler, W') : Type u) :=
  f.kaehler.val.presheaf.map (homOfLE i).op s

lemma pmap_pmap {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (w : (f.kaehlerPresheaf.obj (op W₁) : Type u)) :
    pmap f h₃₂ (pmap f h₂₁ w) = pmap f (h₃₂.trans h₂₁) w := by
  change _ = (f.kaehlerPresheaf.map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op)).hom w
  rw [PresheafOfModules.map_comp_apply]

lemma res_res {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂) (s : (Γ(f.kaehler, W₁) : Type
    u)) :
    res f h₃₂ (res f h₂₁ s) = res f (h₃₂.trans h₂₁) s := by
  change (f.kaehler.val.presheaf.map (homOfLE h₂₁).op ≫ f.kaehler.val.presheaf.map (homOfLE
      h₃₂).op) s = _
  rw [← Functor.map_comp]
  rfl

lemma res_toSh {W' W : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    res f i (f.kaehlerToSections W w) = f.kaehlerToSections W' (pmap f i w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    f.kaehlerPresheaf)).naturality (homOfLE i).op
  exact (congrArg (fun φ => φ.hom w) hnat).symm

lemma toSh_locally_injective {W : X.Opens} (w w' : (f.kaehlerPresheaf.obj (op W) : Type u))
    (h : f.kaehlerToSections W w = f.kaehlerToSections W w') (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ pmap f i w = pmap f i w' := by
  have hli : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) f.kaehlerPresheaf.presheaf) :=
          inferInstance
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) f.kaehlerPresheaf.presheaf) (X := op
        W)
    (show f.kaehlerPresheaf.presheaf.obj (op W) from w) (show f.kaehlerPresheaf.presheaf.obj (op W)
        from w') h
  obtain ⟨V, g, hg, hxV⟩ := hmem x hx
  refine ⟨V, g.le, hxV, ?_⟩
  change (f.kaehlerPresheaf.map (homOfLE g.le).op).hom w = (f.kaehlerPresheaf.map (homOfLE
      g.le).op).hom w'
  rw [show homOfLE g.le = g from Subsingleton.elim _ _]
  exact hg

lemma toSh_locally_surjective {W : X.Opens} (c : (Γ(f.kaehler, W) : Type u)) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ ∃ w : (f.kaehlerPresheaf.obj (op V) : Type u),
      f.kaehlerToSections V w = res f i c := by
  have hls : TopCat.Presheaf.IsLocallySurjective
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) f.kaehlerPresheaf.presheaf) :=
    (inferInstance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) f.kaehlerPresheaf.presheaf))
  obtain ⟨V, i, ⟨w, hw⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp hls W c x hx
  exact ⟨V, i, hxV, show (f.kaehlerPresheaf.obj (op V) : Type u) from w, hw⟩

lemma sections_eq_of_locally_eq {W : X.Opens} (c c' : (Γ(f.kaehler, W) : Type u))
    (h : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ res f i c = res f i c') : c = c' := by
  choose V i hxV hV using h
  let D : TopCat.Sheaf Ab X.toTopCat := ⟨f.kaehler.val.presheaf, f.kaehler.isSheaf⟩
  exact D.eq_of_locally_eq' (fun p : {x // x ∈ W} => V p.1 p.2) W (fun p => homOfLE (i p.1 p.2))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) c c' (fun p => hV p.1 p.2)

end KaehlerSections

namespace KaehlerSections

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

lemma le_left {W : X.Opens} (a b : Γ(X, W)) : X.basicOpen (a * b) ≤ X.basicOpen a :=
  (X.basicOpen_mul a b).le.trans inf_le_left

lemma le_right {W : X.Opens} (a b : Γ(X, W)) : X.basicOpen (a * b) ≤ X.basicOpen b :=
  (X.basicOpen_mul a b).le.trans inf_le_right

theorem glue {W : X.Opens} (hW : IsAffineOpen W) {ι : Type u} [Finite ι] (t : ι → Γ(X, W))
    (ht : Ideal.span (Set.range t) = ⊤)
    (m : ∀ i, (f.kaehlerPresheaf.obj (op (X.basicOpen (t i))) : Type u))
    (hm : ∀ i j, pmap f (le_left (t i) (t j)) (m i) = pmap f (le_right (t i) (t j)) (m j)) :
    ∃! w : (f.kaehlerPresheaf.obj (op W) : Type u), ∀ i, pmap f (X.basicOpen_le (t i)) w = m i := by
  classical
  let algW : Algebra A Γ(X, W) := f.sectionsAlgebra W
  let algD : ∀ g : Γ(X, W), Algebra A Γ(X, X.basicOpen g) := fun g => f.sectionsAlgebra
      (X.basicOpen g)
  have tower : ∀ g : Γ(X, W), IsScalarTower A Γ(X, W) Γ(X, X.basicOpen g) := by
    intro g
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    have := f.constToPresheaf.naturality (homOfLE (X.basicOpen_le g)).op
    have h := congrArg (fun φ => φ.hom a) this
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp,
      RingHom.coe_comp, Function.comp_apply] at h
    exact h
  have hloc : ∀ g : Γ(X, W), IsLocalization.Away g Γ(X, X.basicOpen g) := fun g =>
      hW.isLocalization_basicOpen g
  let κ : ∀ g : Γ(X, W), Ω[Γ(X, W)⁄A] →ₗ[Γ(X, W)] Ω[Γ(X, X.basicOpen g)⁄A] :=
    fun g => KaehlerDifferential.map A A Γ(X, W) Γ(X, X.basicOpen g)
  have hκ : ∀ (g : Γ(X, W)) (w : (f.kaehlerPresheaf.obj (op W) : Type u)),
      pmap f (X.basicOpen_le g) w = κ g (show Ω[Γ(X, W)⁄A] from w) := fun g w => rfl
  have hκloc : ∀ g : Γ(X, W), IsLocalizedModule (Submonoid.powers g) (κ g) := fun g =>
    KaehlerDifferential.isLocalizedModule_map A Γ(X, W) Γ(X, X.basicOpen g) (Submonoid.powers g)
  have smul_def : ∀ (g : Γ(X, W)) (r : Γ(X, W)) (n : Ω[Γ(X, X.basicOpen g)⁄A]),
      r • n = (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom r • n := fun g r n => rfl
  have pmap_smul : ∀ {a b : Γ(X, W)} (hab : X.basicOpen b ≤ X.basicOpen a) (r : Γ(X, W))
      (n : (f.kaehlerPresheaf.obj (op (X.basicOpen a)) : Type u)),
      pmap f hab ((show Ω[Γ(X, X.basicOpen a)⁄A] → (f.kaehlerPresheaf.obj (op (X.basicOpen a)) :
          Type u) from id)
        (r • (show Ω[Γ(X, X.basicOpen a)⁄A] from n))) =
      (show Ω[Γ(X, X.basicOpen b)⁄A] → (f.kaehlerPresheaf.obj (op (X.basicOpen b)) : Type u) from
          id)
        (r • (show Ω[Γ(X, X.basicOpen b)⁄A] from pmap f hab n)) := by
    intro a b hab r n
    have hms := PresheafOfModules.map_smul f.kaehlerPresheaf (homOfLE hab).op
      ((X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom r) n
    refine hms.trans ?_
    change (X.presheaf.map (homOfLE (X.basicOpen_le a)).op ≫ X.presheaf.map (homOfLE hab).op).hom r
        •
        pmap f hab n = (X.presheaf.map (homOfLE (X.basicOpen_le b)).op).hom r • pmap f hab n
    rw [← Functor.map_comp]
    rfl
  let ρ : ∀ i j, Ω[Γ(X, X.basicOpen (t i))⁄A] →ₗ[Γ(X, W)] Ω[Γ(X, X.basicOpen (t i * t j))⁄A] := fun
      i j =>
    { toFun := fun n => show Ω[Γ(X, X.basicOpen (t i * t j))⁄A] from pmap f (le_left (t i) (t j)) n
      map_add' := fun n n' => map_add (f.kaehlerPresheaf.map (homOfLE (le_left (t i) (t
          j))).op).hom n n'
      map_smul' := fun r n => pmap_smul (le_left (t i) (t j)) r n }
  let ρ' : ∀ i j, Ω[Γ(X, X.basicOpen (t j))⁄A] →ₗ[Γ(X, W)] Ω[Γ(X, X.basicOpen (t i * t j))⁄A] :=
      fun i j =>
    { toFun := fun n => show Ω[Γ(X, X.basicOpen (t i * t j))⁄A] from pmap f (le_right (t i) (t j)) n
      map_add' := fun n n' => map_add (f.kaehlerPresheaf.map (homOfLE (le_right (t i) (t
          j))).op).hom n n'
      map_smul' := fun r n => pmap_smul (le_right (t i) (t j)) r n }
  have hρ : ∀ i j, (ρ i j).comp (κ (t i)) = κ (t i * t j) := by
    intro i j
    refine LinearMap.ext fun w => ?_
    change pmap f (le_left (t i) (t j)) (pmap f (X.basicOpen_le (t i)) w) = pmap f (X.basicOpen_le
        (t i * t j)) w
    exact pmap_pmap f _ _ w
  have hρ' : ∀ i j, (ρ' i j).comp (κ (t j)) = κ (t i * t j) := by
    intro i j
    refine LinearMap.ext fun w => ?_
    change pmap f (le_right (t i) (t j)) (pmap f (X.basicOpen_le (t j)) w) = pmap f (X.basicOpen_le
        (t i * t j)) w
    exact pmap_pmap f _ _ w
  have key := IsLocalizedModule.existsUnique_forall_eq_of_span_range_eq_top t ht
    (fun i => κ (t i)) (fun i j => κ (t i * t j)) ρ ρ' hρ hρ'
    (fun i => show Ω[Γ(X, X.basicOpen (t i))⁄A] from m i) (fun i j => hm i j)
  exact key

end KaehlerSections

namespace KaehlerSections

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

lemma exists_finite_family {W : X.Opens} (hW : IsAffineOpen W) (Q : Γ(X, W) → Prop)
    (h : ∀ x ∈ W, ∃ g : Γ(X, W), x ∈ X.basicOpen g ∧ Q g) :
    ∃ (T : Finset Γ(X, W)), Ideal.span (Set.range fun s : ↥T => (s : Γ(X, W))) = ⊤ ∧ ∀ s : ↥T, Q s
        := by
  classical
  choose g hxg hQ using h
  have hspan : Ideal.span (Set.range fun p : {x // x ∈ W} => g p.1 p.2) = ⊤ := by
    rw [← hW.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun s => X.basicOpen_le _) fun x hx => ?_
    exact Opens.mem_iSup.mpr ⟨⟨g x hx, ⟨x, hx⟩, rfl⟩, hxg x hx⟩
  obtain ⟨T, hTsub, hT1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).mp hspan)
  refine ⟨T, ?_, fun s => ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have : Set.range (fun s : ↥T => (s : Γ(X, W))) = (T : Set Γ(X, W)) := by
      exact Subtype.range_coe
    rw [this]; exact hT1
  · obtain ⟨⟨x, hx⟩, hgx⟩ := hTsub s.2
    rw [← hgx]; exact hQ x hx

theorem toSh_injective {W : X.Opens} (hW : IsAffineOpen W) : Function.Injective
    (f.kaehlerToSections W) := by
  classical
  intro w w' h
  have key : ∀ x ∈ W, ∃ g : Γ(X, W), x ∈ X.basicOpen g ∧
      pmap f (X.basicOpen_le g) w = pmap f (X.basicOpen_le g) w' := by
    intro x hx
    obtain ⟨V, i, hxV, hV⟩ := toSh_locally_injective f w w' h x hx
    obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine ⟨g, hxg, ?_⟩
    rw [← pmap_pmap f i hgV w, ← pmap_pmap f i hgV w', hV]
  obtain ⟨T, hT, hTQ⟩ := exists_finite_family hW _ key
  obtain ⟨w₀, -, huniq⟩ := glue f hW (fun s : ↥T => (s : Γ(X, W))) hT
    (fun s => pmap f (X.basicOpen_le _) w) (fun i j => by rw [pmap_pmap, pmap_pmap])
  have e1 : w = w₀ := huniq w (fun i => rfl)
  have e2 : w' = w₀ := huniq w' (fun i => (hTQ i).symm)
  rw [e1, e2]

theorem toSh_surjective {U : X.Opens} (hU : IsAffineOpen U) : Function.Surjective
    (f.kaehlerToSections U) := by
  classical
  intro c
  have key : ∀ x ∈ U, ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧
      ∃ w : (f.kaehlerPresheaf.obj (op (X.basicOpen g)) : Type u),
        f.kaehlerToSections (X.basicOpen g) w = res f (X.basicOpen_le g) c := by
    intro x hx
    obtain ⟨V, i, hxV, w, hw⟩ := toSh_locally_surjective f c x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine ⟨g, hxg, pmap f hgV w, ?_⟩
    rw [← res_toSh, hw, res_res]
  obtain ⟨T, hT, hTQ⟩ := exists_finite_family hU _ key
  choose m hm using hTQ
  have hcompat : ∀ i j : ↥T, pmap f (le_left (i : Γ(X, U)) j) (m i) = pmap f (le_right (i : Γ(X,
      U)) j) (m j) := by
    intro i j
    apply toSh_injective f (hU.basicOpen ((i : Γ(X, U)) * j))
    rw [← res_toSh, ← res_toSh, hm i, hm j, res_res, res_res]
  obtain ⟨w₀, hw₀, -⟩ := glue f hU (fun s : ↥T => (s : Γ(X, U))) hT m hcompat
  refine ⟨w₀, ?_⟩
  have hcov : ∀ x ∈ U, ∃ s : ↥T, x ∈ X.basicOpen (s : Γ(X, U)) := by
    intro x hx
    have hsup : ⨆ s : ↥(Set.range fun s : ↥T => (s : Γ(X, U))), X.basicOpen (s : Γ(X, U)) = U :=
      hU.iSup_basicOpen_eq_self_iff.mpr hT
    have hx' : x ∈ (⨆ s : ↥(Set.range fun s : ↥T => (s : Γ(X, U))), X.basicOpen (s : Γ(X, U))) := by
      rw [hsup]; exact hx
    obtain ⟨⟨_, ⟨s, rfl⟩⟩, hs⟩ := Opens.mem_iSup.mp hx'
    exact ⟨s, hs⟩
  apply sections_eq_of_locally_eq f
  intro x hx
  obtain ⟨s, hs⟩ := hcov x hx
  refine ⟨X.basicOpen (s : Γ(X, U)), X.basicOpen_le _, hs, ?_⟩
  rw [res_toSh, hw₀ s, hm s]

end KaehlerSections

end AffineDifferentialSections
end NOSProofs
end AbelianVarieties
end

noncomputable section
namespace AbelianVarieties.NOSProofs.AffineDifferentialSections
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
universe u
theorem s4root_AlgebraicGeometry_Scheme_Hom_kaehlerToSections_bijective_of_isAffineOpen
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (f.kaehlerToSections U) := by
  exact ⟨KaehlerSections.toSh_injective f hU, KaehlerSections.toSh_surjective f hU⟩

end AbelianVarieties.NOSProofs.AffineDifferentialSections

alias AlgebraicGeometry.Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen := AbelianVarieties.NOSProofs.AffineDifferentialSections.s4root_AlgebraicGeometry_Scheme_Hom_kaehlerToSections_bijective_of_isAffineOpen

end

section

namespace AbelianVarieties
namespace NOSProofs
namespace AffineExteriorSections
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace ExteriorSections
open AbelianVarieties.NOSProofs.AffineDifferentialSections.KaehlerSections
  (pmap pmap_pmap res_toSh exists_finite_family le_left le_right)

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)

noncomputable abbrev pre : X.PresheafOfModules :=
  (Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val

noncomputable def unitD (W : X.Opens) : (⋀[Γ(X, W)]^d Γ(f.kaehler, W)) → Γ(f.topDifferentials d, W)
    :=
  fun w => ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f
      d)).app
    (op W) (show (pre f d).obj (op W) from w)

lemma topToSections_eq (W : X.Opens) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    f.topToSections d W s = unitD f d W (exteriorPower.map d (f.kaehlerToSectionsₗ W) s) := rfl

lemma unitD_add (W : X.Opens) (w w' : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (w + w') = unitD f d W w + unitD f d W w' :=
  map_add (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f
      d)).app
    (op W)).hom _ _

lemma unitD_smul (W : X.Opens) (r : Γ(X, W)) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (r • w) = r • unitD f d W w :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f d)).app
    (op W)).hom.map_smul r _

noncomputable abbrev resD {W' W : X.Opens} (h : W' ≤ W) (s : Γ(f.topDifferentials d, W)) :
    Γ(f.topDifferentials d, W') :=
  (f.topDifferentials d).presheaf.map (homOfLE h).op s

lemma resD_resD {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂) (s : Γ(f.topDifferentials d,
    W₁)) :
    resD f d h₃₂ (resD f d h₂₁ s) = resD f d (h₃₂.trans h₂₁) s := by
  change ((f.topDifferentials d).presheaf.map (homOfLE h₂₁).op ≫
    (f.topDifferentials d).presheaf.map (homOfLE h₃₂).op) s = _
  rw [← Functor.map_comp]
  rfl

lemma resD_smul {W' W : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : Γ(f.topDifferentials d, W)) :
    resD f d h (r • s) = X.presheaf.map (homOfLE h).op r • resD f d h s :=
  Scheme.Modules.map_smul _ (homOfLE h) r s

noncomputable abbrev preMap {W W' : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    ⋀[Γ(X, W')]^d Γ(f.kaehler, W') :=
  show ⋀[Γ(X, W')]^d Γ(f.kaehler, W') from (pre f d).map (homOfLE h).op (show (pre f d).obj (op W)
      from w)

lemma preMap_ιMulti {W W' : X.Opens} (h : W' ≤ W) (m : Fin d → Γ(f.kaehler, W)) :
    preMap f d h (exteriorPower.ιMulti _ d m) =
      exteriorPower.ιMulti _ d (fun k => (f.kaehler.presheaf.map (homOfLE h).op : Γ(f.kaehler, W) ⟶
          _) (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti d f.kaehler.val (homOfLE h).op m

lemma preMap_preMap {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂) (w : ⋀[Γ(X, W₁)]^d
    Γ(f.kaehler, W₁)) :
    preMap f d h₃₂ (preMap f d h₂₁ w) = preMap f d (h₃₂.trans h₂₁) w := by
  change _ = (pre f d).map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op) (show (pre f d).obj (op W₁) from w)
  rw [PresheafOfModules.map_comp_apply]

lemma resD_unitD {W' W : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    resD f d h (unitD f d W w) = unitD f d W' (preMap f d h w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (pre f d))).naturality (homOfLE h).op
  exact (congrArg (fun φ => φ.hom (show (pre f d).obj (op W) from w)) hnat).symm

lemma unitD_locally_injective {W : X.Opens} (w w' : ⋀[Γ(X, W)]^d Γ(f.kaehler, W))
    (h : unitD f d W w = unitD f d W w') (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ preMap f d i w = preMap f d i w' := by
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre f d).presheaf) (X := op W)
    (show (pre f d).presheaf.obj (op W) from w) (show (pre f d).presheaf.obj (op W) from w') h
  obtain ⟨V, g, hg, hxV⟩ := hmem x hx
  refine ⟨V, g.le, hxV, ?_⟩
  change (pre f d).map (homOfLE g.le).op (show (pre f d).obj (op W) from w) =
    (pre f d).map (homOfLE g.le).op (show (pre f d).obj (op W) from w')
  rw [show homOfLE g.le = g from Subsingleton.elim _ _]
  exact hg

lemma unitD_locally_surjective {W : X.Opens} (c : Γ(f.topDifferentials d, W)) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ ∃ w : ⋀[Γ(X, V)]^d Γ(f.kaehler, V), unitD f d V w = resD f
        d i c := by
  have hls : TopCat.Presheaf.IsLocallySurjective
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre f d).presheaf) :=
    (inferInstance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre f d).presheaf))
  obtain ⟨V, i, ⟨w, hw⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp hls W c x hx
  exact ⟨V, i, hxV, show ⋀[Γ(X, V)]^d Γ(f.kaehler, V) from w, hw⟩

lemma sections_eq_of_locally_eq {W : X.Opens} (c c' : Γ(f.topDifferentials d, W))
    (h : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ resD f d i c = resD f d i c') : c = c' := by
  choose V i hxV hV using h
  let D : TopCat.Sheaf Ab X.toTopCat := ⟨(f.topDifferentials d).presheaf, (f.topDifferentials
      d).isSheaf⟩
  exact D.eq_of_locally_eq' (fun p : {x // x ∈ W} => V p.1 p.2) W (fun p => homOfLE (i p.1 p.2))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) c c' (fun p => hV p.1 p.2)

noncomputable abbrev preK : X.PresheafOfModules := PresheafOfModules.exteriorPower d
    f.kaehlerPresheaf

noncomputable abbrev emap {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj
    (op W))) :
    ⋀[Γ(X, W')]^d (f.kaehlerPresheaf.obj (op W')) :=
  show ⋀[Γ(X, W')]^d (f.kaehlerPresheaf.obj (op W')) from
    (preK f d).map (homOfLE h).op (show (preK f d).obj (op W) from s)

lemma emap_ιMulti {W W' : X.Opens} (h : W' ≤ W) (m : Fin d → (f.kaehlerPresheaf.obj (op W) : Type
    u)) :
    emap f d h (exteriorPower.ιMulti _ d m) = exteriorPower.ιMulti _ d (fun k => pmap f h (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti d f.kaehlerPresheaf (homOfLE h).op m

lemma emap_emap {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (s : ⋀[Γ(X, W₁)]^d (f.kaehlerPresheaf.obj (op W₁))) :
    emap f d h₃₂ (emap f d h₂₁ s) = emap f d (h₃₂.trans h₂₁) s := by
  change _ = (preK f d).map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op) (show (preK f d).obj (op W₁) from
      s)
  rw [PresheafOfModules.map_comp_apply]

lemma emap_add {W W' : X.Opens} (h : W' ≤ W) (s s' : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    emap f d h (s + s') = emap f d h s + emap f d h s' :=
  map_add ((preK f d).map (homOfLE h).op).hom _ _

lemma emap_smul {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : ⋀[Γ(X, W)]^d
    (f.kaehlerPresheaf.obj (op W))) :
    emap f d h (r • s) = X.presheaf.map (homOfLE h).op r • emap f d h s :=
  (preK f d).map_smul (homOfLE h).op r (show (preK f d).obj (op W) from s)

noncomputable abbrev Λ (W : X.Opens) :
    ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)) →ₗ[Γ(X, W)] ⋀[Γ(X, W)]^d Γ(f.kaehler, W) :=
  exteriorPower.map d (f.kaehlerToSectionsₗ W)

lemma preMap_Λ {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    preMap f d h (Λ f d W s) = Λ f d W' (emap f d h s) := by
  let η : f.kaehlerPresheaf ⟶ f.kaehler.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      f.kaehlerPresheaf
  let ηd : preK f d ⟶ pre f d :=
    PresheafOfModules.exteriorPowerMap (R := X.sheaf.obj) d η
  exact (PresheafOfModules.naturality_apply ηd (homOfLE h).op s).symm

lemma resD_top {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    resD f d h (f.topToSections d W s) = f.topToSections d W' (emap f d h s) := by
  rw [topToSections_eq, topToSections_eq, resD_unitD, preMap_Λ]

lemma Λ_bijective {W : X.Opens} (hW : IsAffineOpen W) : Function.Bijective (Λ f d W) := by
  have hb : Function.Bijective (f.kaehlerToSectionsₗ W) :=
    AlgebraicGeometry.Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hW
  let e := LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W) hb
  let E : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)) ≃ₗ[Γ(X, W)] ⋀[Γ(X, W)]^d Γ(f.kaehler, W) :=
    LinearEquiv.ofLinearMap (exteriorPower.map d e.toLinearMap) (exteriorPower.map d
        e.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
  have : (E : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)) →ₗ[Γ(X, W)] ⋀[Γ(X, W)]^d Γ(f.kaehler, W))
      = Λ f d W := rfl
  rw [← this]
  exact E.bijective

end ExteriorSections

namespace ExteriorSections
open AbelianVarieties.NOSProofs.AffineDifferentialSections.KaehlerSections
  (pmap pmap_pmap res_toSh exists_finite_family le_left le_right)

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)

theorem glue {W : X.Opens} (hW : IsAffineOpen W) {ι : Type u} [Finite ι] (t : ι → Γ(X, W))
    (ht : Ideal.span (Set.range t) = ⊤)
    (m : ∀ i, ⋀[Γ(X, X.basicOpen (t i))]^d (f.kaehlerPresheaf.obj (op (X.basicOpen (t i)))))
    (hm : ∀ i j, emap f d (le_left (t i) (t j)) (m i) = emap f d (le_right (t i) (t j)) (m j)) :
    ∃! s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)), ∀ i, emap f d (X.basicOpen_le (t i)) s = m
        i := by
  classical
  let algW : Algebra A Γ(X, W) := f.sectionsAlgebra W
  let algD : ∀ g : Γ(X, W), Algebra A Γ(X, X.basicOpen g) := fun g => f.sectionsAlgebra
      (X.basicOpen g)
  have tower : ∀ g : Γ(X, W), IsScalarTower A Γ(X, W) Γ(X, X.basicOpen g) := by
    intro g
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    have := f.constToPresheaf.naturality (homOfLE (X.basicOpen_le g)).op
    have h := congrArg (fun φ => φ.hom a) this
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      CommRingCat.hom_comp] at h
    exact h
  have hloc : ∀ g : Γ(X, W), IsLocalization.Away g Γ(X, X.basicOpen g) := fun g =>
      hW.isLocalization_basicOpen g
  let κ : ∀ g : Γ(X, W), Ω[Γ(X, W)⁄A] →ₗ[Γ(X, W)] Ω[Γ(X, X.basicOpen g)⁄A] :=
    fun g => KaehlerDifferential.map A A Γ(X, W) Γ(X, X.basicOpen g)
  have hκ : ∀ (g : Γ(X, W)) (w : (f.kaehlerPresheaf.obj (op W) : Type u)),
      pmap f (X.basicOpen_le g) w = κ g (show Ω[Γ(X, W)⁄A] from w) := fun g w => rfl
  have hκloc : ∀ g : Γ(X, W), IsLocalizedModule (Submonoid.powers g) (κ g) := fun g =>
    KaehlerDifferential.isLocalizedModule_map A Γ(X, W) Γ(X, X.basicOpen g) (Submonoid.powers g)
  have towerΩ : ∀ g : Γ(X, W), IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) (Ω[Γ(X, X.basicOpen g)⁄A])
      :=
    fun g => KaehlerDifferential.isScalarTower_of_tower A Γ(X, X.basicOpen g)
  let modN : ∀ g : Γ(X, W), Module Γ(X, W) (f.kaehlerPresheaf.obj (op (X.basicOpen g))) :=
    fun g => (inferInstance : Module Γ(X, W) (Ω[Γ(X, X.basicOpen g)⁄A]))
  have towerN : ∀ g : Γ(X, W),
      IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) (f.kaehlerPresheaf.obj (op (X.basicOpen g))) :=
    fun g => towerΩ g
  have emap_smulW : ∀ {a b : Γ(X, W)} (hab : X.basicOpen b ≤ X.basicOpen a) (r : Γ(X, W))
      (s : ⋀[Γ(X, X.basicOpen a)]^d (f.kaehlerPresheaf.obj (op (X.basicOpen a)))),
      emap f d hab (r • s) = r • emap f d hab s := by
    intro a b hab r s
    rw [← algebraMap_smul Γ(X, X.basicOpen a) r s, emap_smul,
      ← algebraMap_smul Γ(X, X.basicOpen b) r (emap f d hab s)]
    congr 1
    change (X.presheaf.map (homOfLE (X.basicOpen_le a)).op ≫ X.presheaf.map (homOfLE hab).op).hom r
        = _
    rw [← Functor.map_comp]
    rfl
  let E : ∀ g : Γ(X, W), ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)) →ₗ[Γ(X, W)]
      ⋀[Γ(X, X.basicOpen g)]^d (f.kaehlerPresheaf.obj (op (X.basicOpen g))) := fun g =>
    { toFun := fun s => emap f d (X.basicOpen_le g) s
      map_add' := fun s s' => emap_add f d _ s s'
      map_smul' := fun r s => by
        rw [RingHom.id_apply, ← algebraMap_smul Γ(X, X.basicOpen g) r (emap f d _ s)]
        exact emap_smul f d _ r s }
  have hEloc : ∀ g : Γ(X, W), IsLocalizedModule (Submonoid.powers g) (E g) := fun g => by
    exact @IsLocalizedModule.of_forall_apply_iotaMulti_eq _ _ (Submonoid.powers g) Γ(X, X.basicOpen
        g)
      _ _ _ _ _ _ _ _ _ _ (towerΩ g) (κ g) (hκloc g) d (E g)
      (fun mm => emap_ιMulti f d (X.basicOpen_le g) mm)
  let ρ : ∀ i j, ⋀[Γ(X, X.basicOpen (t i))]^d (f.kaehlerPresheaf.obj (op (X.basicOpen (t i))))
      →ₗ[Γ(X, W)]
      ⋀[Γ(X, X.basicOpen (t i * t j))]^d (f.kaehlerPresheaf.obj (op (X.basicOpen (t i * t j)))) :=
          fun i j =>
    { toFun := fun s => emap f d (le_left (t i) (t j)) s
      map_add' := fun s s' => emap_add f d _ s s'
      map_smul' := fun r s => emap_smulW (le_left (t i) (t j)) r s }
  let ρ' : ∀ i j, ⋀[Γ(X, X.basicOpen (t j))]^d (f.kaehlerPresheaf.obj (op (X.basicOpen (t j))))
      →ₗ[Γ(X, W)]
      ⋀[Γ(X, X.basicOpen (t i * t j))]^d (f.kaehlerPresheaf.obj (op (X.basicOpen (t i * t j)))) :=
          fun i j =>
    { toFun := fun s => emap f d (le_right (t i) (t j)) s
      map_add' := fun s s' => emap_add f d _ s s'
      map_smul' := fun r s => emap_smulW (le_right (t i) (t j)) r s }
  have hρ : ∀ i j, (ρ i j).comp (E (t i)) = E (t i * t j) := by
    intro i j
    refine LinearMap.ext fun s => ?_
    change emap f d (le_left (t i) (t j)) (emap f d (X.basicOpen_le (t i)) s) = emap f d
        (X.basicOpen_le (t i * t j)) s
    rw [emap_emap]
  have hρ' : ∀ i j, (ρ' i j).comp (E (t j)) = E (t i * t j) := by
    intro i j
    refine LinearMap.ext fun s => ?_
    change emap f d (le_right (t i) (t j)) (emap f d (X.basicOpen_le (t j)) s) = emap f d
        (X.basicOpen_le (t i * t j)) s
    rw [emap_emap]
  exact IsLocalizedModule.existsUnique_forall_eq_of_span_range_eq_top t ht
    (fun i => E (t i)) (fun i j => E (t i * t j)) ρ ρ' hρ hρ' m (fun i j => hm i j)

theorem top_injective {W : X.Opens} (hW : IsAffineOpen W) : Function.Injective (f.topToSections d
    W) := by
  classical
  intro s s' h
  have key : ∀ x ∈ W, ∃ g : Γ(X, W), x ∈ X.basicOpen g ∧
      emap f d (X.basicOpen_le g) s = emap f d (X.basicOpen_le g) s' := by
    intro x hx
    rw [topToSections_eq, topToSections_eq] at h
    obtain ⟨V, i, hxV, hV⟩ := unitD_locally_injective f d _ _ h x hx
    obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine ⟨g, hxg, (Λ_bijective f d (hW.basicOpen g)).1 ?_⟩
    have e1 : ∀ s₁ : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)),
        Λ f d (X.basicOpen g) (emap f d (X.basicOpen_le g) s₁) = preMap f d hgV (preMap f d i (Λ f
            d W s₁)) := by
      intro s₁; rw [preMap_preMap, preMap_Λ]
    rw [e1, e1, hV]
  obtain ⟨T, hT, hTQ⟩ := exists_finite_family hW _ key
  obtain ⟨s₀, -, huniq⟩ := glue f d hW (fun u : ↥T => (u : Γ(X, W))) hT
    (fun u => emap f d (X.basicOpen_le _) s) (fun i j => by rw [emap_emap, emap_emap])
  have e1 : s = s₀ := huniq s (fun i => rfl)
  have e2 : s' = s₀ := huniq s' (fun i => (hTQ i).symm)
  rw [e1, e2]

theorem top_surjective {U : X.Opens} (hU : IsAffineOpen U) : Function.Surjective (f.topToSections d
    U) := by
  classical
  intro c
  have key : ∀ x ∈ U, ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧
      ∃ s : ⋀[Γ(X, X.basicOpen g)]^d (f.kaehlerPresheaf.obj (op (X.basicOpen g))),
        f.topToSections d (X.basicOpen g) s = resD f d (X.basicOpen_le g) c := by
    intro x hx
    obtain ⟨V, i, hxV, w, hw⟩ := unitD_locally_surjective f d c x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    obtain ⟨s, hs⟩ := (Λ_bijective f d (hU.basicOpen g)).2 (preMap f d hgV w)
    refine ⟨g, hxg, s, ?_⟩
    rw [topToSections_eq, hs, ← resD_unitD, hw, resD_resD]
  obtain ⟨T, hT, hTQ⟩ := exists_finite_family hU _ key
  choose m hm using hTQ
  have hcompat : ∀ i j : ↥T, emap f d (le_left (i : Γ(X, U)) j) (m i) = emap f d (le_right (i :
      Γ(X, U)) j) (m j) := by
    intro i j
    apply top_injective f d (hU.basicOpen ((i : Γ(X, U)) * j))
    rw [← resD_top, ← resD_top, hm i, hm j, resD_resD, resD_resD]
  obtain ⟨s₀, hs₀, -⟩ := glue f d hU (fun u : ↥T => (u : Γ(X, U))) hT m hcompat
  refine ⟨s₀, ?_⟩
  have hcov : ∀ x ∈ U, ∃ u : ↥T, x ∈ X.basicOpen (u : Γ(X, U)) := by
    intro x hx
    have hsup : ⨆ u : ↥(Set.range fun u : ↥T => (u : Γ(X, U))), X.basicOpen (u : Γ(X, U)) = U :=
      hU.iSup_basicOpen_eq_self_iff.mpr hT
    have hx' : x ∈ (⨆ u : ↥(Set.range fun u : ↥T => (u : Γ(X, U))), X.basicOpen (u : Γ(X, U))) := by
      rw [hsup]; exact hx
    obtain ⟨⟨_, ⟨u, rfl⟩⟩, hu⟩ := Opens.mem_iSup.mp hx'
    exact ⟨u, hu⟩
  apply sections_eq_of_locally_eq f d
  intro x hx
  obtain ⟨u, hu⟩ := hcov x hx
  refine ⟨X.basicOpen (u : Γ(X, U)), X.basicOpen_le _, hu, ?_⟩
  rw [resD_top, hs₀ u, hm u]

end ExteriorSections

end AffineExteriorSections
end NOSProofs
end AbelianVarieties
end

noncomputable section
namespace AbelianVarieties.NOSProofs.AffineExteriorSections
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
universe u
theorem s4root_AlgebraicGeometry_Scheme_Hom_topToSections_bijective_of_isAffineOpen
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (f.topToSections d U) := by
  exact ⟨ExteriorSections.top_injective f d hU, ExteriorSections.top_surjective f d hU⟩

end AbelianVarieties.NOSProofs.AffineExteriorSections

alias AlgebraicGeometry.Scheme.Hom.topToSections_bijective_of_isAffineOpen := AbelianVarieties.NOSProofs.AffineExteriorSections.s4root_AlgebraicGeometry_Scheme_Hom_topToSections_bijective_of_isAffineOpen

end

end Src_DotTwoNeronPort155
