import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M053
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M059
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M073
import Conjectures.Erdos.MerelMaximalWeil.M076
import Conjectures.Erdos.MerelMaximalWeil.M082
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M086
import Conjectures.Erdos.MerelMaximalWeil.M088
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M092
import Conjectures.Erdos.MerelMaximalWeil.M094
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M098
import Conjectures.Erdos.MerelMaximalWeil.M122

section Src_DotTwoChevalleyDegreeFreeMergedDraft

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

open AbelianVarieties.NOSProofs.KernelTorsor

theorem exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] [IsAffine N] [GeometricallyConnected (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ) (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1]
    [QuasiCompact q.1]
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [IsAffine M] [ConnectedSpace M]
    (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ) [SmoothOfRelativeDimension m (j ≫ fQ)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ G) (LP : RelativeGroupLaw k (ι ≫ f)),
      IsClosedImmersion ι ∧ IsAffine P ∧ ConnectedSpace P ∧
      SmoothOfRelativeDimension (h + m) (ι ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)),
        NeronModelInfra.schemeHomOverComp (LP.mul t x y) (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ y : SchemeHomOver t (ι ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) = x) ↔
          ∃ z : SchemeHomOver t (j ≫ fQ),
            NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
              NeronModelInfra.schemeHomOverComp x q) := by
  classical
  let P : Scheme.{u} := pullback q.1 j
  let ι : P ⟶ G := pullback.fst q.1 j
  let π : P ⟶ M := pullback.snd q.1 j
  have hιf : ι ≫ f = π ≫ j ≫ fQ := by
    change pullback.fst q.1 j ≫ f = pullback.snd q.1 j ≫ j ≫ fQ
    calc pullback.fst q.1 j ≫ f = (pullback.fst q.1 j ≫ q.1) ≫ fQ := by rw [Category.assoc, q.2]
      _ = (pullback.snd q.1 j ≫ j) ≫ fQ := by rw [pullback.condition]
      _ = pullback.snd q.1 j ≫ j ≫ fQ := by rw [Category.assoc]
  have : Flat q.1 := by
    have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
    infer_instance
  have hqaff : IsAffineHom q.1 := by
    have : MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
      AlgebraicGeometry.IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact
    obtain ⟨e, he⟩ :=
      exists_pullback_iso_pullback_of_comp_eq_one_iff k f L i fQ LQ q hq hker
    have : IsAffineHom (pullback.snd (i ≫ f) f) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback (i ≫ f) f) inferInstance
    have hsnd : IsAffineHom (pullback.snd q.1 q.1) := by
      rw [← he]; infer_instance
    exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := q.1) (g := q.1)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsnd
  have : IsAffineHom π :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback q.1 j) hqaff
  have hPaff : IsAffine P := isAffine_of_isAffineHom π
  let toG : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}, SchemeHomOver t (ι ≫ f) →
      SchemeHomOver t f :=
    fun a => NeronModelInfra.schemeHomOverComp a (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f)
  let toM : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}, SchemeHomOver t (ι ≫ f) →
      SchemeHomOver t (j ≫ fQ) :=
    fun a => ⟨a.1 ≫ π, by rw [Category.assoc, ← hιf, ← Category.assoc]; exact a.2⟩
  have hGM : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (a : SchemeHomOver t (ι ≫ f)),
      NeronModelInfra.schemeHomOverComp (toG a) q =
        NeronModelInfra.schemeHomOverComp (toM a) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) := by
    intro T t a
    apply Subtype.ext
    change (a.1 ≫ ι) ≫ q.1 = (a.1 ≫ π) ≫ j
    rw [Category.assoc, Category.assoc, pullback.condition]
  let mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z :
      SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ :
          SchemeHomOver (j ≫ fQ) fQ) →
      SchemeHomOver t (ι ≫ f) :=
    fun x z hxz => ⟨pullback.lift x.1 z.1 (congrArg Subtype.val hxz), by
      rw [← Category.assoc]; erw [pullback.lift_fst]; exact x.2⟩
  have toG_mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z :
      SchemeHomOver t (j ≫ fQ))
      (hxz : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ :
          SchemeHomOver (j ≫ fQ) fQ)),
      toG (mkP x z hxz) = x := fun x z hxz => Subtype.ext (pullback.lift_fst _ _ _)
  have toM_mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z :
      SchemeHomOver t (j ≫ fQ))
      (hxz : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ :
          SchemeHomOver (j ≫ fQ) fQ)),
      toM (mkP x z hxz) = z := fun x z hxz => Subtype.ext (pullback.lift_snd _ _ _)
  have toG_inj : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (a b : SchemeHomOver t (ι ≫
      f)),
      toG a = toG b → a = b := fun a b hab =>
    Subtype.ext ((cancel_mono ι).mp (congrArg Subtype.val hab))
  have toG_comp : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec
      (CommRingCat.of k))
      (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (c : SchemeHomOver t (ι ≫ f)),
      toG (GoodReductionJacobian.schemeHomOverComp ψ hψ c) = GoodReductionJacobian.schemeHomOverComp
          ψ hψ (toG c) :=
    fun t t' ψ hψ c => Subtype.ext (Category.assoc _ _ _)
  let LP : RelativeGroupLaw k (ι ≫ f) :=
    { mul := fun t a b => mkP (L.mul t (toG a) (toG b)) (LM.mul t (toM a) (toM b))
        (by rw [hq, hj, hGM, hGM])
      one := fun t => mkP (L.one t) (LM.one t)
        (by rw [Torsor.map_one L LQ q hq, Torsor.map_one LM LQ ⟨j, rfl⟩ hj])
      inv := fun t a => mkP (L.inv t (toG a)) (LM.inv t (toM a))
        (by rw [Torsor.map_inv L LQ q hq, Torsor.map_inv LM LQ ⟨j, rfl⟩ hj, hGM])
      mul_assoc := fun t a b c => toG_inj _ _ (by simp only [toG_mkP]; rw [L.mul_assoc])
      one_mul := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.one_mul])
      mul_one := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.mul_one])
      inv_mul_cancel := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.inv_mul_cancel])
      mul_natural := fun t t' ψ hψ a b => toG_inj _ _ (by
        rw [toG_comp]
        simp only [toG_mkP]
        rw [L.mul_natural, toG_comp, toG_comp]) }
  refine ⟨P, ι, LP, inferInstance, hPaff, ?_, ?_, ?_, ?_⟩
  · exact GoodReductionJacobian.RelativeGroupLaw.connectedSpace_pullback_of_comp_eq_one_iff k f L i
      fQ LQ q hq hker h j
  · have : MorphismProperty.IsStableUnderBaseChange
        (@SmoothOfRelativeDimension h : MorphismProperty Scheme.{u}) :=
      smoothOfRelativeDimension_isStableUnderBaseChange h
    have : SmoothOfRelativeDimension h π :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (@SmoothOfRelativeDimension h : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback q.1 j) inferInstance
    rw [hιf]; infer_instance
  · intro T t a b
    exact toG_mkP (L.mul t (toG a) (toG b)) (LM.mul t (toM a) (toM b)) (by rw [hq, hj, hGM, hGM])
  · intro T t x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨toM a, (hGM a).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨mkP x z hz.symm, toG_mkP x z hz.symm⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ¬ IsProper f) :
    IsAffine G ∨
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i ∧ ConnectedSpace H ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨V, hVne, P, p, hPs, hPl, hPi, ι, hιo, hι, a, hc, hu, ha, W, hW, hst, hWg, P₀, hP₀, he⟩ :=
    GoodReductionJacobian.PartialAction.exists_compatible_stable_defined_one_of_not_isProper k f L g
        hG
  have : Nonempty (V : Scheme.{u}) := hVne
  have : IsSeparated p := hPs
  have : LocallyOfFiniteType p := hPl
  have : IsIntegral P := hPi
  have : IsOpenImmersion ι := hιo
  by_cases hmov : ∃ (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀),
      a.act γ₀ P₀ hγ₀ ≠ P₀
  · obtain ⟨γ₀, hγ₀, hne⟩ := hmov
    obtain ⟨H, i, LH, hi, hhom, hrange, hdim⟩ :=
      GoodReductionJacobian.PartialAction.exists_isClosedImmersion_range_ne_univ_of_act_ne k f L g p
          a hu ha W hW hWg hst
        P₀ hP₀ he γ₀ hγ₀ hne
    have : IsClosedImmersion i := hi
    exact Or.inr (exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
      k f L g i LH hhom hrange hdim)
  · push Not at hmov
    refine Or.inl (GoodReductionJacobian.PartialAction.isAffine_of_forall_exists_defined_act_eq k f
        L p V ι hι a hc
      hu ha P₀ (fun t γ => ?_))
    exact GoodReductionJacobian.PartialAction.exists_defined_act_eq_of_forall_act_eq k f L p a ha P₀
        he
      (fun γ hd => hmov γ hd) t γ

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.RosenlichtDecomposition

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

namespace Decomposition
open GoodReductionJacobian.RelativeGroupLaw hiding fibre IsHom mul_inv_cancel mul_assoc one_mul mul_one inv_mul_cancel
open GoodReductionJacobian

open AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction
  (comp_eq_transition comp_lawMul comp_lawOne comp_lawNsmul comp_lawInv
   IsHom eq_of_comp_mono_eq isCommutative_of_isHom_mono
   castLaw castLaw_mul_val castLaw_isCommutative castLaw_isHom
   idPt constPt constPt_coe comp_constPt constPt_id comp_idPt)
open DotTwoMerel.ActualKernelLawDraft
open scoped DotTwoMerel.ActualKernelLawDraft

section Translate

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

def translate (L : RelativeGroupLaw k f) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    SchemeHomOver f f :=
  L.mul f (idPt f) (constPt f s)

theorem comp_translate (L : RelativeGroupLaw k f) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
    f)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (translate L s) = L.mul t x (constPt t s) := by
  rw [translate, comp_lawMul, comp_idPt, comp_constPt]

theorem translate_comp_translate_inv (L : RelativeGroupLaw k f)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    (translate L s).1 ≫ (translate L (L.inv _ s)).1 = 𝟙 G := by
  have key : constPt f (L.inv _ s) = L.inv f (constPt f s) :=
    L.inv_natural (𝟙 (Spec (CommRingCat.of k))) f f (Category.comp_id f) s
  have h : NeronModelInfra.schemeHomOverComp (translate L s) (translate L (L.inv _ s)) = idPt f
      := by
    rw [comp_translate, translate, L.mul_assoc, key, L.mul_inv_cancel, L.mul_one]
  exact congrArg Subtype.val h

abbrev pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G :=
  x.1.base (IsLocalRing.closedPoint k)

theorem pt_comp {H : Scheme.{u}} {fH : H ⟶ Spec (CommRingCat.of k)}
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (φ : SchemeHomOver f fH) :
    pt (NeronModelInfra.schemeHomOverComp x φ) = φ.1.base (pt x) := by
  exact Scheme.Hom.comp_apply x.1 φ.1
    (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k)

theorem isClosed_pt [IsAlgClosed k] [LocallyOfFiniteType f]
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : IsClosed ({pt x} : Set G) :=
  ((pointEquivClosedPoint f) x).2

theorem eq_of_pt_eq [IsAlgClosed k] [LocallyOfFiniteType f]
    {x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f} (h : pt x = pt y) : x = y :=
  (pointEquivClosedPoint f).injective (Subtype.ext h)

theorem exists_pt_eq [IsAlgClosed k] [LocallyOfFiniteType f] {z : G} (hz : IsClosed ({z} : Set G)) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, pt x = z :=
  ⟨(pointEquivClosedPoint f).symm ⟨z, hz⟩, by
    have := (pointEquivClosedPoint f).apply_symm_apply ⟨z, hz⟩
    exact congrArg Subtype.val this⟩

end Translate

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

theorem exists_complement {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (g : ℕ) [SmoothOfRelativeDimension g f]
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    (LA : RelativeGroupLaw k (j ≫ f)) (a : ℕ) [SmoothOfRelativeDimension a (j ≫ f)]
    (hj : IsHom LA L ⟨j, rfl⟩) (n : ℕ) (hn : 0 < n) (π : SchemeHomOver f (j ≫ f)) (hπ : IsHom L LA
        π)
    (hπj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (j ≫ f)),
      NeronModelInfra.schemeHomOverComp
        (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f)) π = LA.nsmul t n
            x) :
    ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension (g - a) (i ≫ f) ∧
      a ≤ g ∧ IsHom LN L ⟨i, rfl⟩ ∧
      Surjective
        (L.mul (pullback.fst (j ≫ f) (i ≫ f) ≫ j ≫ f)
          ⟨pullback.fst (j ≫ f) (i ≫ f) ≫ j, Category.assoc _ _ _⟩
          ⟨pullback.snd (j ≫ f) (i ≫ f) ≫ i,
            (Category.assoc _ _ _).trans pullback.condition.symm⟩).1 := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth a (j ≫ f)
  have hAc : LA.IsCommutative := isCommutative_of_isHom_mono hc ⟨j, rfl⟩ hj
  set jG : SchemeHomOver (j ≫ f) f := ⟨j, rfl⟩ with hjG
  obtain ⟨L₀, h0hom, h0comm, h0ker, h0lift⟩ := exists_kerLaw L LA π hπ
  set ι₀ : SchemeHomOver (kerStr LA π) f := kerIncl LA π with hι₀
  have hf₀ : ι₀.1 ≫ f = kerStr LA π := ι₀.2
  have : LocallyOfFiniteType (kerStr LA π) := by rw [← hf₀]; infer_instance
  have : QuasiCompact (kerStr LA π) := by rw [← hf₀]; infer_instance
  obtain ⟨N, i₁, L₁, h, hci₁, hirr, hsm₁, -, -, -, -, hhom₁, -, S, hSfin, hcov⟩ :=
    exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k L₀
  have : IsClosedImmersion i₁ := hci₁
  have : IrreducibleSpace N := hirr
  set i : N ⟶ G := i₁ ≫ ι₀.1 with hi
  have ei : i₁ ≫ kerStr LA π = i ≫ f := by rw [hi, Category.assoc, hf₀]
  set LN : RelativeGroupLaw k (i ≫ f) := castLaw ei L₁ with hLN
  have h1hom : IsHom L₁ L₀ ⟨i₁, rfl⟩ := hhom₁
  have hLNhom : IsHom LN L ⟨i, rfl⟩ :=
    castLaw_isHom ei L₁ L (NeronModelInfra.schemeHomOverComp ⟨i₁, rfl⟩ ι₀) (h1hom.comp h0hom)
  have : IsClosedImmersion i := by rw [hi]; infer_instance
  have hsmN : SmoothOfRelativeDimension h (i ≫ f) := by rw [← ei]; exact hsm₁
  have hNker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp y ⟨i, rfl⟩) π =
        LA.one t := by
    intro T t y
    have : NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        NeronModelInfra.schemeHomOverComp
          (NeronModelInfra.schemeHomOverComp (⟨y.1, by rw [ei]; exact y.2⟩ : SchemeHomOver t (i₁ ≫
              kerStr LA π))
            (⟨i₁, rfl⟩ : SchemeHomOver (i₁ ≫ kerStr LA π) (kerStr LA π))) ι₀ := by
      apply Subtype.ext
      simp only [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, hi]
    rw [this, h0ker]
  have hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (m : SchemeHomOver t (i ≫ f)), ∃ m' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp m' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp m (⟨i, rfl⟩ : SchemeHomOver (i ≫ f)
              f)))
            (L.inv t x) := by
    intro T t x m
    refine ⟨m, ?_⟩
    let : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
    change _ = x * _ * x⁻¹
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  obtain ⟨Q, fQ, LQ, q, hQsep, hQqc, hQsm, hhg, hqsm, hqsurj, hqhom, hQcomm, hqker⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g i LN h hLNhom hnormal
  have : IsSeparated fQ := hQsep
  have : QuasiCompact fQ := hQqc
  have : SmoothOfRelativeDimension (g - h) fQ := hQsm
  have : Surjective q.1 := hqsurj
  have : Smooth fQ := SmoothOfRelativeDimension.smooth (g - h) fQ
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
  have hqH : IsHom L LQ q := hqhom
  set u : A ⟶ Q := j ≫ q.1 with hu_def
  have hu : u ≫ fQ = j ≫ f := by rw [hu_def, Category.assoc, q.2]
  have : IsProper (u ≫ fQ) := by rw [hu]; infer_instance
  have : IsProper u := IsProper.of_comp u fQ
  have hCA : IsClosed (Set.range u.base) := u.isClosedMap.isClosed_range
  have hAab : AbelianSchemePropertyBundle k (j ≫ f) :=
    ⟨inferInstance, inferInstance, fun s => by
      have : (j ≫ f).base ⁻¹' {s} = Set.univ :=
        Set.eq_univ_of_forall fun _w => Subsingleton.elim _ _
      rw [this]; exact isConnected_univ, ⟨LA⟩⟩
  have : IsIntegral A := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace (j ≫ f)
  have hdimA : topologicalKrullDim A = a :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le (j ≫ f) a)
      (SmoothOfRelativeDimension.le_topologicalKrullDim (j ≫ f) a)
  obtain ⟨hnFinite, hnSurjective⟩ :=
    DotTwoMerel.PositiveCharMultiplicationDraft.finite_and_surjective_schemeNsmul_algClosed
      LA hAc a n hdimA hn.ne'
  have : Surjective (LA.schemeNsmul n) := hnSurjective
  have : LocallyOfFiniteType (LA.schemeNsmul n) := by
    have e : LA.schemeNsmul n ≫ (j ≫ f) = j ≫ f := LA.schemeNsmul_over n
    have : LocallyOfFiniteType (LA.schemeNsmul n ≫ j ≫ f) := by rw [e]; infer_instance
    exact locallyOfFiniteType_of_comp _ (j ≫ f)
  have hdec₀ : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      ∃ s ∈ S, ∃ (a' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ f))
        (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)),
        let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointCommGroup hc (𝟙
            (Spec (CommRingCat.of k)))
        x * (NeronModelInfra.schemeHomOverComp s ι₀)⁻¹ =
          NeronModelInfra.schemeHomOverComp a' jG * NeronModelInfra.schemeHomOverComp y ⟨i, rfl⟩
              := by
    intro x
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointCommGroup hc (𝟙 (Spec
        (CommRingCat.of k)))
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ f)) := LA.pointCommGroup hAc
        (𝟙 (Spec (CommRingCat.of k)))
    obtain ⟨a₀, ha₀⟩ :=
      AlgebraicGeometry.exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
        (LA.schemeNsmul n) (NeronModelInfra.schemeHomOverComp x π).1
    let a' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ f) :=
      ⟨a₀, by rw [← LA.schemeNsmul_over n, ← Category.assoc, ha₀]; exact
          (NeronModelInfra.schemeHomOverComp x π).2⟩
    have ha' : LA.nsmul _ n a' = NeronModelInfra.schemeHomOverComp x π := by
      have := comp_lawNsmul LA a' n (idPt (j ≫ f))
      rw [comp_idPt] at this
      rw [← this]
      exact Subtype.ext ha₀
    have hk : NeronModelInfra.schemeHomOverComp (x * (NeronModelInfra.schemeHomOverComp a' jG)⁻¹) π
        =
        LA.one _ := by
      change NeronModelInfra.schemeHomOverComp
        (L.mul _ x (L.inv _ (NeronModelInfra.schemeHomOverComp a' jG))) π = _
      rw [hπ, hπ.inv]
      change NeronModelInfra.schemeHomOverComp x π *
        (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a' jG) π)⁻¹ = 1
      rw [hπj, ha', mul_inv_cancel]
    obtain ⟨y₁, hy₁⟩ := h0lift _ _ hk
    obtain ⟨s, hs, y, hy⟩ := hcov y₁
    refine ⟨s, hs, a', ⟨y.1, by rw [← ei]; exact y.2⟩, ?_⟩
    have hy' : NeronModelInfra.schemeHomOverComp y₁ ι₀ =
        NeronModelInfra.schemeHomOverComp s ι₀ *
          NeronModelInfra.schemeHomOverComp ⟨y.1, by rw [← ei]; exact y.2⟩ ⟨i, rfl⟩ := by
      rw [hy, h0hom]
      congr 1
    rw [hy₁] at hy'
    set Y := NeronModelInfra.schemeHomOverComp
      (⟨y.1, by rw [← ei]; exact y.2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f))
      (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) with hY
    set Aa := NeronModelInfra.schemeHomOverComp a' jG with hAa
    set s' := NeronModelInfra.schemeHomOverComp s ι₀ with hs'
    calc x * s'⁻¹ = x * Aa⁻¹ * Aa * s'⁻¹ := by rw [inv_mul_cancel_right]
      _ = Aa * Y := by
          rw [hy', mul_inv_eq_iff_eq_mul, mul_comm s' Y, mul_assoc Y s' Aa, mul_comm s' Aa,
            ← mul_assoc, mul_comm Y Aa]
  let Z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (kerStr LA π) → Set G := fun s =>
    (translate L (L.inv _ (NeronModelInfra.schemeHomOverComp s ι₀))).1.base ⁻¹'
      (q.1.base ⁻¹' Set.range u.base)
  have hZcl : ∀ s, IsClosed (Z s) := fun s =>
    (hCA.preimage q.1.continuous).preimage (Scheme.Hom.continuous _)
  have hZmem : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, ∃ s ∈ S, pt x ∈ Z s := by
    intro x
    obtain ⟨s, hs, a', y, hxy⟩ := hdec₀ x
    refine ⟨s, hs, ?_⟩
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointCommGroup hc (𝟙 (Spec
        (CommRingCat.of k)))
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fQ) := LQ.pointCommGroup (hQcomm
        hc) (𝟙 (Spec (CommRingCat.of k)))
    change (translate L _).1.base (pt x) ∈ q.1.base ⁻¹' Set.range u.base
    have e1 : (translate L (L.inv _ (NeronModelInfra.schemeHomOverComp s ι₀))).1.base (pt x) =
        pt (x * (NeronModelInfra.schemeHomOverComp s ι₀)⁻¹) := by
      rw [← pt_comp x (translate L _), comp_translate, constPt_id]
      rfl
    rw [e1, Set.mem_preimage, ← pt_comp _ q, hxy]
    change pt (NeronModelInfra.schemeHomOverComp (L.mul _ (NeronModelInfra.schemeHomOverComp a' jG)
      (NeronModelInfra.schemeHomOverComp y ⟨i, rfl⟩)) q) ∈ _
    rw [hqH, (hqker _ (NeronModelInfra.schemeHomOverComp y ⟨i, rfl⟩)).mpr ⟨y, rfl⟩, LQ.mul_one]
    refine ⟨pt a', ?_⟩
    rw [pt_comp, pt_comp, hu_def, Scheme.Hom.comp_apply]
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace (j ≫ f)
  have hUnion : (⋃ s ∈ S, Z s) = Set.univ := by
    have hcl : IsClosed (⋃ s ∈ S, Z s) := hSfin.isClosed_biUnion fun s _ => hZcl s
    apply Set.eq_univ_of_univ_subset
    rw [← closure_closedPoints (X := G)]
    refine closure_minimal ?_ hcl
    intro z hz
    obtain ⟨x, rfl⟩ := exists_pt_eq (f := f) hz
    obtain ⟨s, hs, hmem⟩ := hZmem x
    exact Set.mem_biUnion hs hmem
  have : IrreducibleSpace G := by
    obtain ⟨G₀, i₀', -, hoi, -, hirr', hrange', -⟩ :=
      exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
        k L
    rw [PreconnectedSpace.connectedComponent_eq_univ, Set.range_eq_univ] at hrange'
    rw [irreducibleSpace_def, Set.top_eq_univ, ← Set.image_univ_of_surjective hrange']
    exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ G₀) _ i₀'.continuous.continuousOn
  obtain ⟨s₀, -, hZs₀⟩ : ∃ s ∈ S, Z s = Set.univ := by
    have hirrG := (IrreducibleSpace.isIrreducible_univ G)
    rw [isIrreducible_iff_sUnion_isClosed] at hirrG
    obtain ⟨z, hz, hz'⟩ := hirrG (hSfin.toFinset.image Z)
      (fun z hz => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
        exact hZcl s)
      (by
        intro w _
        have hw : w ∈ ⋃ s ∈ S, Z s := hUnion.symm ▸ Set.mem_univ w
        obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.mp hw
        exact Set.mem_sUnion.mpr ⟨Z s, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s,
            hSfin.mem_toFinset.mpr hs, rfl⟩), hws⟩)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨s, hSfin.mem_toFinset.mp hs, Set.eq_univ_of_univ_subset hz'⟩
  have hall : ∀ z : G, q.1.base z ∈ Set.range u.base := by
    intro z
    have h2 : (translate L (L.inv _ (NeronModelInfra.schemeHomOverComp s₀ ι₀))).1.base
        ((translate L (NeronModelInfra.schemeHomOverComp s₀ ι₀)).1.base z) = z := by
      rw [← Scheme.Hom.comp_apply, translate_comp_translate_inv]
      rfl
    have h1 : (translate L (NeronModelInfra.schemeHomOverComp s₀ ι₀)).1.base z ∈ Z s₀ :=
      hZs₀.symm ▸ Set.mem_univ _
    change (translate L (L.inv _ (NeronModelInfra.schemeHomOverComp s₀ ι₀))).1.base
        ((translate L (NeronModelInfra.schemeHomOverComp s₀ ι₀)).1.base z) ∈
      q.1.base ⁻¹' Set.range u.base at h1
    rw [h2] at h1
    exact h1
  have hdec : ∀ z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      ∃ (a' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ f))
        (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)),
        z = L.mul _ (NeronModelInfra.schemeHomOverComp a' jG) (NeronModelInfra.schemeHomOverComp y
            ⟨i, rfl⟩) := by
    intro z
    obtain ⟨p, hp⟩ := hall (pt z)
    have hqz : IsClosed ({q.1.base (pt z)} : Set Q) := by
      rw [← pt_comp z q]; exact isClosed_pt (f := fQ) _
    have hF : IsClosed (u.base ⁻¹' {q.1.base (pt z)}) := hqz.preimage u.continuous
    have hFne : (u.base ⁻¹' {q.1.base (pt z)} ∩ closedPoints A).Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      have := closure_inter_closedPoints hF
      rw [hcon, closure_empty] at this
      have hpF : p ∈ u.base ⁻¹' {q.1.base (pt z)} := hp
      rw [← this] at hpF
      exact hpF
    obtain ⟨p₀, hp₀F, hp₀cl⟩ := hFne
    obtain ⟨a', ha'⟩ := exists_pt_eq (f := j ≫ f) (mem_closedPoints_iff.mp hp₀cl)
    have hQpt : NeronModelInfra.schemeHomOverComp z q =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a' jG) q := by
      apply eq_of_pt_eq (f := fQ)
      rw [pt_comp, pt_comp, pt_comp, hjG, ha']
      change _ = q.1.base (j.base p₀)
      rw [← Scheme.Hom.comp_apply]
      exact hp₀F.symm
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointCommGroup hc (𝟙 (Spec
        (CommRingCat.of k)))
    let : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fQ) := LQ.pointCommGroup (hQcomm
        hc) (𝟙 (Spec (CommRingCat.of k)))
    have hk : NeronModelInfra.schemeHomOverComp (z * (NeronModelInfra.schemeHomOverComp a' jG)⁻¹) q
        =
        LQ.one _ := by
      change NeronModelInfra.schemeHomOverComp
        (L.mul _ z (L.inv _ (NeronModelInfra.schemeHomOverComp a' jG))) q = _
      rw [hqH, hqH.inv, hQpt]
      exact mul_inv_cancel _
    obtain ⟨y, hy⟩ := (hqker _ _).mp hk
    refine ⟨a', y, ?_⟩
    change z = NeronModelInfra.schemeHomOverComp a' jG * NeronModelInfra.schemeHomOverComp y ⟨i,
        rfl⟩
    rw [hy, mul_comm, inv_mul_cancel_right]
  set tT : pullback (j ≫ f) (i ≫ f) ⟶ Spec (CommRingCat.of k) := pullback.fst (j ≫ f) (i ≫ f) ≫ j ≫
      f
    with htT
  set xA : SchemeHomOver tT f := ⟨pullback.fst (j ≫ f) (i ≫ f) ≫ j, Category.assoc _ _ _⟩ with hxA
  set xN : SchemeHomOver tT f := ⟨pullback.snd (j ≫ f) (i ≫ f) ≫ i,
    (Category.assoc _ _ _).trans pullback.condition.symm⟩ with hxN
  set m := L.mul tT xA xN with hm
  have : LocallyOfFiniteType tT := by rw [htT]; infer_instance
  have : LocallyOfFiniteType (m.1 ≫ f) := by rw [m.2]; infer_instance
  have : LocallyOfFiniteType m.1 := locallyOfFiniteType_of_comp _ f
  have : QuasiCompact tT := by rw [htT]; infer_instance
  have : QuasiCompact (m.1 ≫ f) := by rw [m.2]; infer_instance
  have : QuasiCompact m.1 := MorphismProperty.of_postcomp (W := @QuasiCompact) (W' :=
      @QuasiSeparated)
    m.1 f inferInstance inferInstance
  have hsurjm : Surjective m.1 := by
    apply AlgebraicGeometry.surjective_of_forall_exists_comp_eq_of_isAlgClosed m.1 f
    intro zpt hz
    obtain ⟨a', y, hzy⟩ := hdec ⟨zpt, hz⟩
    refine ⟨pullback.lift a'.1 y.1 (by rw [a'.2, y.2]), ?_⟩
    set x' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tT :=
      ⟨pullback.lift a'.1 y.1 (by rw [a'.2, y.2]), by rw [htT, pullback.lift_fst_assoc, a'.2]⟩ with
          hx'
    have e := congrArg Subtype.val (comp_lawMul L x' xA xN)
    have eA : NeronModelInfra.schemeHomOverComp x' xA = NeronModelInfra.schemeHomOverComp a' jG :=
      Subtype.ext (by simp only [NeronModelInfra.schemeHomOverComp_coe, hxA, hjG, hx',
          pullback.lift_fst_assoc])
    have eN : NeronModelInfra.schemeHomOverComp x' xN =
        NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) :=
      Subtype.ext (by simp only [NeronModelInfra.schemeHomOverComp_coe, hxN, hx',
          pullback.lift_snd_assoc])
    rw [eA, eN, ← hzy] at e
    simpa only [NeronModelInfra.schemeHomOverComp_coe, hm] using e
  have : Surjective u := ⟨by
    rw [← Set.range_eq_univ, Set.eq_univ_iff_forall]
    intro w
    obtain ⟨z, rfl⟩ := q.1.surjective w
    exact hall z⟩
  have : UniversallyClosed fQ := by
    have : UniversallyClosed (u ≫ fQ) := by rw [hu]; infer_instance
    exact UniversallyClosed.of_comp_surjective u fQ
  have : IsProper fQ := ⟨⟩
  have : ConnectedSpace Q := Function.Surjective.connectedSpace q.1.surjective q.1.continuous
  have : QuasiCompact q.1 := by
    have : QuasiCompact (q.1 ≫ fQ) := by rw [q.2]; infer_instance
    exact QuasiCompact.of_comp q.1 fQ
  obtain ⟨v, hv⟩ :=
    DotTwoMerel.RosenlichtSliceDraft.exists_desc_of_kills_quotient_kernel
      L LQ LA i q π
      (fun t x y => hqH t x y) (fun t x => hqH.inv t x)
      (fun t x y => hπ t x y) (fun t x => hπ.inv t x)
      (fun t x hx => (hqker t x).mp hx) hNker
  have huv : u ≫ v = LA.schemeNsmul n := by
    rw [hu_def, Category.assoc, hv]
    have h0 := congrArg Subtype.val (hπj (j ≫ f) (idPt (j ≫ f)))
    simpa only [NeronModelInfra.schemeHomOverComp_coe, RelativeGroupLaw.schemeNsmul,
      RelativeGroupLaw.idPoint, idPt, Category.id_comp, hjG] using h0
  have : IsFinite (u ≫ v) := huv.symm ▸ hnFinite
  have : IsFinite u := DotTwoMerel.RosenlichtSliceDraft.isFinite_of_proper_and_finite_composite u v
  have hdimQ : topologicalKrullDim Q = (g - h : ℕ) :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le fQ (g - h))
      (SmoothOfRelativeDimension.le_topologicalKrullDim fQ (g - h))
  have hdim' : ((a : ℕ) : WithBot ℕ∞) = ((g - h : ℕ) : WithBot ℕ∞) :=
    hdimA.symm.trans
      ((DotTwoMerel.RosenlichtSliceDraft.dim_eq_of_finite_surjective u).trans hdimQ)
  have hag : a = g - h := by exact_mod_cast hdim'
  have hh : h = g - a := by omega
  subst hh
  exact ⟨N, i, LN, inferInstance, inferInstance, hsmN, by omega, hLNhom, hsurjm⟩

end Main

end Decomposition
end
end AbelianVarieties.NOSProofs.RosenlichtDecomposition

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.RosenlichtDecomposition.Decomposition

universe u

theorem exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    (LA : RelativeGroupLaw k (j ≫ f)) (a : ℕ) [SmoothOfRelativeDimension a (j ≫ f)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ f)),
      NeronModelInfra.schemeHomOverComp (LA.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))) :
    ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension (g - a) (i ≫ f) ∧
      a ≤ g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Surjective
        (L.mul (pullback.fst (j ≫ f) (i ≫ f) ≫ j ≫ f)
          ⟨pullback.fst (j ≫ f) (i ≫ f) ≫ j, Category.assoc _ _ _⟩
          ⟨pullback.snd (j ≫ f) (i ≫ f) ≫ i,
            (Category.assoc _ _ _).trans pullback.condition.symm⟩).1 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth a (j ≫ f)
  obtain ⟨n, π, hn, hπ, hπj⟩ :=
    exists_retraction_up_to_nsmul_of_proper_subgroup
      k f L hc j LA hj
  obtain ⟨N, i, LN, h1, h2, h3, h4, h5, h6⟩ :=
    exists_complement k f L hc g j LA a hj n hn π hπ hπj
  exact ⟨N, i, LN, h1, h2, h3, h4, h5, h6⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.PropernessCriterion

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

namespace Core
open AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction
  (castLaw castLaw_mul_val)
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian

section Laws

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

abbrev IsHom (L : RelativeGroupLaw k f) {N : Scheme.{u}} (i : N ⟶ G)
    (LN : RelativeGroupLaw k (i ≫ f)) : Prop :=
  AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction.IsHom LN L ⟨i, rfl⟩

def NoAffSub (L : RelativeGroupLaw k f) : Prop :=
  ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
    IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
    IsHom L i LN → h = 0

theorem eq_of_comp_incl_eq {N : Scheme.{u}} (i : N ⟶ G) [Mono i] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} {x y : SchemeHomOver t (i ≫ f)}
    (hxy : NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) : x = y :=
  AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction.eq_of_comp_mono_eq
    ⟨i, rfl⟩ hxy

theorem isCommutative_of_isHom (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {N : Scheme.{u}} (i : N ⟶ G) [Mono i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : IsHom L i LN) : LN.IsCommutative :=
AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction.isCommutative_of_isHom_mono
    hc ⟨i, rfl⟩ hi

end Laws

section Subgroups

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

theorem isHom_id (L : RelativeGroupLaw k f) :
    IsHom L (𝟙 G) (castLaw (Category.id_comp f).symm L) := by
  intro T t x y
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, castLaw_mul_val, Category.comp_id]
  congr 2

theorem noAffSub_of_isHom (L : RelativeGroupLaw k f) (hG : NoAffSub L)
    {H : Scheme.{u}} (i : H ⟶ G) [IsClosedImmersion i] (LH : RelativeGroupLaw k (i ≫ f))
    (hi : IsHom L i LH) : NoAffSub LH := by
  intro N i' LN h hci hNa hNc hNs hhom
  have e : i' ≫ i ≫ f = (i' ≫ i) ≫ f := (Category.assoc i' i f).symm
  have hs : SmoothOfRelativeDimension h ((i' ≫ i) ≫ f) := by rw [Category.assoc]; exact hNs
  refine hG N (i' ≫ i) (castLaw e LN) h inferInstance hNa hNc hs ?_
  intro T t x y
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, castLaw_mul_val]
  set x' : SchemeHomOver t (i' ≫ i ≫ f) := ⟨x.1, by rw [e]; exact x.2⟩ with hx'
  set y' : SchemeHomOver t (i' ≫ i ≫ f) := ⟨y.1, by rw [e]; exact y.2⟩ with hy'
  have h1 := congrArg Subtype.val (hhom t x' y')
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h1
  have h2 := congrArg Subtype.val
    (hi t (NeronModelInfra.schemeHomOverComp x' (⟨i', rfl⟩ : SchemeHomOver (i' ≫ i ≫ f) (i ≫ f)))
      (NeronModelInfra.schemeHomOverComp y' (⟨i', rfl⟩ : SchemeHomOver (i' ≫ i ≫ f) (i ≫ f))))
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h2
  rw [← Category.assoc, h1, h2]
  congr 2

end Subgroups

section Induction

theorem isProper_of_noAffSub (k : Type u) [Field k] [IsAlgClosed k] :
    ∀ (g : ℕ) {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
      [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
      (L : RelativeGroupLaw k f) (_ : L.IsCommutative) [SmoothOfRelativeDimension g f]
      (_ : NoAffSub L), IsProper f := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro G f _ _ _ L hc _ hG
    by_contra hnp
    rcases isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
        k f L g hnp with hAff | ⟨H, i, LH, h, hci, hHc, hHs, hhom, h1, hlt⟩
    · have hs : SmoothOfRelativeDimension g (𝟙 G ≫ f) := by rw [Category.id_comp]; infer_instance
      have hg0 : g = 0 := hG G (𝟙 G) (castLaw (Category.id_comp f).symm L) g inferInstance hAff
        inferInstance hs (isHom_id L)
      subst hg0
      have : IsFinite f :=
        AlgebraicGeometry.IsFinite.of_smoothOfRelativeDimension_zero_of_field f
      exact hnp inferInstance
    · have hHcomm : LH.IsCommutative := isCommutative_of_isHom L hc i LH hhom
      have hHno : NoAffSub LH := noAffSub_of_isHom L hG i LH hhom
      have hHproper : IsProper (i ≫ f) := ih h hlt (i ≫ f) LH hHcomm hHno
      obtain ⟨N, i₂, LN, hci₂, hNc, hNs, -, hhom₂, hsurj⟩ :=
        exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative
          k f L hc g i LH h hhom
      have hNcomm : LN.IsCommutative := isCommutative_of_isHom L hc i₂ LN hhom₂
      have hNno : NoAffSub LN := noAffSub_of_isHom L hG i₂ LN hhom₂
      have hNproper : IsProper (i₂ ≫ f) := ih (g - h) (by omega) (i₂ ≫ f) LN hNcomm hNno
      set m := L.mul (pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i ≫ f)
          ⟨pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i, Category.assoc _ _ _⟩
          ⟨pullback.snd (i ≫ f) (i₂ ≫ f) ≫ i₂,
            (Category.assoc _ _ _).trans pullback.condition.symm⟩ with hm
      have : Surjective m.1 := hsurj
      have hmf : m.1 ≫ f = pullback.fst (i ≫ f) (i₂ ≫ f) ≫ i ≫ f := m.2
      have huc : UniversallyClosed (m.1 ≫ f) := by rw [hmf]; infer_instance
      have hucf : UniversallyClosed f := UniversallyClosed.of_comp_surjective m.1 f
      have hsm : Smooth f := SmoothOfRelativeDimension.smooth g f
      exact hnp ((isProper_iff f).mpr ⟨inferInstance, hucf, inferInstance⟩)

end Induction

end Core
end AbelianVarieties.NOSProofs.PropernessCriterion

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.PropernessCriterion.Core

universe u
theorem isProper_of_forall_isAffine_isClosedImmersion_eq_zero
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) →
      h = 0) :
    IsProper f :=
  isProper_of_noAffSub k g f L hc hG

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.ChevalleyAssembly

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

namespace Assembly
open AbelianVarieties.NOSProofs.PropernessCriterion.Core
  (IsHom eq_of_comp_incl_eq isCommutative_of_isHom)
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian

section Subgroups

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

theorem exists_conj_eq_of_isCommutative (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {N : Scheme.{u}} (i : N ⟶ G) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t f) (n : SchemeHomOver t (i ≫ f)) :
    ∃ n' : SchemeHomOver t (i ≫ f),
      NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f)
            f)))
          (L.inv t x) :=
  ⟨n, by rw [hc t x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]⟩

theorem geometricallyConnected_of_connectedSpace {N : Scheme.{u}}
    {fN : N ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType fN] [QuasiCompact fN] [ConnectedSpace N]
    (LN : RelativeGroupLaw k fN) : GeometricallyConnected fN := by
  obtain ⟨G₀, i₀, L₀, hopen, _, _, _, hgc, hrange, _⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      k LN
  have hsurj : Surjective i₀ := ⟨by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _⟩
  have : IsIso i₀ := (isIso_iff_isOpenImmersion_and_surjective i₀).mpr ⟨hopen, hsurj⟩
  have : MorphismProperty.RespectsIso
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) := by
    rw [GeometricallyConnected.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@GeometricallyConnected : MorphismProperty Scheme.{u}) i₀ fN).mp hgc

end Subgroups

section Family

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

def AffSub (L : RelativeGroupLaw k f) (h : ℕ) : Prop :=
  ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)),
    IsClosedImmersion i ∧ IsAffine N ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      IsHom L i LN

end Family

section Assembly

theorem exists_affSub_ne_zero (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ¬ IsProper f) : ∃ h, AffSub L h ∧ h ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hG
  refine isProper_of_forall_isAffine_isClosedImmersion_eq_zero
    k f L hc g ?_
  intro N i LN h hci hNa hNc hNs hhom
  exact hcon h ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩

theorem le_of_affSub (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (g : ℕ) [SmoothOfRelativeDimension g f]
    (h : ℕ) (hh : AffSub L h) : h ≤ g := by
  obtain ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩ := hh
  obtain ⟨Q, fQ, LQ, q, -, -, -, hle, -⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g i LN h hhom (exists_conj_eq_of_isCommutative L hc i)
  exact hle

end Assembly

end Assembly
end AbelianVarieties.NOSProofs.ChevalleyAssembly

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.ChevalleyAssembly.Assembly
open AbelianVarieties.NOSProofs.PropernessCriterion.Core (isCommutative_of_isHom)

universe u
theorem exists_isAffine_isClosedImmersion_abelianSchemePropertyBundle_of_not_isProper_degree_free
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ)
      (A : Scheme.{u}) (fA : A ⟶ Spec (CommRingCat.of k)) (LA : RelativeGroupLaw k fA) (a : ℕ)
      (q : SchemeHomOver f fA),
      IsClosedImmersion i ∧ IsAffine N ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      LN.IsCommutative ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      AbelianSchemePropertyBundle k fA ∧ SmoothOfRelativeDimension a fA ∧ LA.IsCommutative ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
              ∧
      SmoothOfRelativeDimension h q.1 ∧ Surjective q.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LA.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) ∧
      g = h + a ∧ 1 ≤ h := by
  classical
  obtain ⟨h₁, hh₁, hh₁0⟩ := exists_affSub_ne_zero k f L hc g hG
  have hbound : ∀ h, AffSub L h → h ≤ g := le_of_affSub k f L hc g
  set h₀ := Nat.findGreatest (fun h => AffSub L h) g with hh₀def
  have hmem : AffSub L h₀ := Nat.findGreatest_spec (hbound h₁ hh₁) hh₁
  have hmax : ∀ h, AffSub L h → h ≤ h₀ := fun h hh => Nat.le_findGreatest (hbound h hh) hh
  have h₀pos : 1 ≤ h₀ := by
    have := hmax h₁ hh₁
    omega
  have h₀le : h₀ ≤ g := hbound h₀ hmem
  obtain ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩ := hmem
  obtain ⟨Q, fQ, LQ, q, hsep, hqc, hQs, -, hqs, hsurj, hqhom, hQcomm, hker⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g i LN h₀ hhom (exists_conj_eq_of_isCommutative L hc i)
  have hqqc : QuasiCompact q.1 := by
    have : QuasiCompact (q.1 ≫ fQ) := by rw [q.2]; infer_instance
    exact QuasiCompact.of_comp q.1 fQ
  have hNsm : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h₀ (i ≫ f)
  have hNgc : GeometricallyConnected (i ≫ f) := geometricallyConnected_of_connectedSpace LN
  have hQcore : ∀ (M : Scheme.{u}) (j : M ⟶ Q) (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ),
      IsClosedImmersion j → IsAffine M → ConnectedSpace M → SmoothOfRelativeDimension m (j ≫ fQ) →
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ fQ)),
        NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
            (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) →
      m = 0 := by
    intro M j LM m hcj hMa hMc hMs hjhom
    obtain ⟨P, ι, LP, hcι, hPa, hPc, hPs, hιhom, -⟩ :=
      exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
        k f L i fQ LQ q h₀ hqhom hker j LM m hjhom
    have hle := hmax (h₀ + m) ⟨P, ι, LP, hcι, hPa, hPc, hPs, hιhom⟩
    omega
  have hQconn : ConnectedSpace Q := by
    have hr : Set.range q.1.base = Set.univ := Set.range_eq_univ.mpr q.1.surjective
    exact connectedSpace_iff_univ.mpr (hr ▸ isConnected_range q.1.continuous)
  have hproper : IsProper fQ :=
    isProper_of_forall_isAffine_isClosedImmersion_eq_zero
      k fQ LQ (hQcomm hc) (g - h₀) hQcore
  have hbundle : AbelianSchemePropertyBundle k fQ :=
    { smooth := SmoothOfRelativeDimension.smooth (g - h₀) fQ
      proper := hproper
      connectedFibres := fun s => by
        have huniv : fQ.base ⁻¹' {s} = Set.univ :=
          Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
        rw [huniv]
        exact isConnected_univ
      hasGroupLaw := ⟨LQ⟩ }
  exact ⟨N, i, LN, h₀, Q, fQ, LQ, g - h₀, q, hci, hNa, hNc, hNs,
    isCommutative_of_isHom L hc i LN hhom, hhom, hbundle, hQs, hQcomm hc, hqhom, hqs, hsurj, hker,
    by omega, h₀pos⟩

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoChevalleyDegreeFreeMergedDraft

section Src_DotTwoNeronPort184

noncomputable local instance kaehlerPresheafModuleLocInst184b.{w} {A : Type w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U))
      ((AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf f).obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace AbelianVarieties.NOSProofs.InvariantTopForms

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian
open AlgebraicGeometry.Scheme.Hom
  (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
   isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
   eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
   isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension)

universe u

noncomputable section

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g)

theorem comp_mulMap {Z : Scheme.{u}} (ψ : Z ⟶ pullback g g) :
    ψ ≫ mulMap g LG =
      (LG.mul (ψ ≫ pullback.fst g g ≫ g) ⟨ψ ≫ pullback.fst g g, rfl⟩
        ⟨ψ ≫ pullback.snd g g, by rw [Category.assoc, ← pullback.condition]⟩).1 := by
  have hψ : ψ ≫ (pullback.fst g g ≫ g) = ψ ≫ pullback.fst g g ≫ g := rfl
  have key := congrArg Subtype.val (LG.mul_natural (pullback.fst g g ≫ g) (ψ ≫ pullback.fst g g ≫ g)
    ψ hψ
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  exact key

abbrev GGG : Scheme.{u} := pullback (pullback.fst g g ≫ g) g

abbrev p12 : GGG g ⟶ pullback g g := pullback.fst (pullback.fst g g ≫ g) g

abbrev p3 : GGG g ⟶ G := pullback.snd (pullback.fst g g ≫ g) g

abbrev tGGG : GGG g ⟶ Spec (CommRingCat.of K) := p12 g ≫ pullback.fst g g ≫ g

def Pa : SchemeHomOver (tGGG g) g := ⟨p12 g ≫ pullback.fst g g, rfl⟩

def Pb : SchemeHomOver (tGGG g) g := ⟨p12 g ≫ pullback.snd g g, by rw [Category.assoc, ←
  pullback.condition]⟩

def Py : SchemeHomOver (tGGG g) g :=
  ⟨p3 g, by change p3 g ≫ g = p12 g ≫ pullback.fst g g ≫ g; rw [← Category.assoc]; exact
    pullback.condition.symm⟩

@[local simp] lemma Pa_val : (Pa g).1 = p12 g ≫ pullback.fst g g := rfl
@[local simp] lemma Pb_val : (Pb g).1 = p12 g ≫ pullback.snd g g := rfl
@[local simp] lemma Py_val : (Py g).1 = p3 g := rfl

def Pby : SchemeHomOver (tGGG g) g := LG.mul (tGGG g) (Pb g) (Py g)

def Pab : SchemeHomOver (tGGG g) g := LG.mul (tGGG g) (Pa g) (Pb g)

def Paby : SchemeHomOver (tGGG g) g := LG.mul (tGGG g) (Pa g) (Pby g LG)

def Pab_y : SchemeHomOver (tGGG g) g := LG.mul (tGGG g) (Pab g LG) (Py g)

theorem Pab_y_eq_Paby : Pab_y g LG = Paby g LG := LG.mul_assoc (tGGG g) (Pa g) (Pb g) (Py g)

def k1 : GGG g ⟶ pullback g g := pullback.lift (Pa g).1 (Pby g LG).1 (by rw [(Pa g).2, (Pby g
  LG).2])

def k2 : GGG g ⟶ pullback g g := pullback.lift (Pb g).1 (Py g).1 (by rw [(Pb g).2, (Py g).2])

def k3 : GGG g ⟶ pullback g g := pullback.lift (Pab g LG).1 (Py g).1 (by rw [(Pab g LG).2, (Py
  g).2])

@[local simp] lemma k1_fst : k1 g LG ≫ pullback.fst g g = p12 g ≫ pullback.fst g g :=
  pullback.lift_fst _ _ _
@[local simp] lemma k1_snd : k1 g LG ≫ pullback.snd g g = (Pby g LG).1 := pullback.lift_snd _ _ _
@[local simp] lemma k2_fst : k2 g ≫ pullback.fst g g = p12 g ≫ pullback.snd g g :=
  pullback.lift_fst _ _ _
@[local simp] lemma k2_snd : k2 g ≫ pullback.snd g g = p3 g := pullback.lift_snd _ _ _
@[local simp] lemma k3_fst : k3 g LG ≫ pullback.fst g g = (Pab g LG).1 := pullback.lift_fst _ _ _
@[local simp] lemma k3_snd : k3 g LG ≫ pullback.snd g g = p3 g := pullback.lift_snd _ _ _

theorem comp_mulMap_eq {Z : Scheme.{u}} (t : Z ⟶ Spec (CommRingCat.of K)) (ψ : Z ⟶ pullback g g)
    (x y : SchemeHomOver t g) (hx : ψ ≫ pullback.fst g g = x.1) (hy : ψ ≫ pullback.snd g g = y.1) :
    ψ ≫ mulMap g LG = (LG.mul t x y).1 := by
  have ht : ψ ≫ (pullback.fst g g ≫ g) = t := by rw [← Category.assoc, hx, x.2]
  have key := congrArg Subtype.val (LG.mul_natural (pullback.fst g g ≫ g) t ψ ht
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  have h1 : schemeHomOverComp ψ ht ⟨pullback.fst g g, rfl⟩ = x := Subtype.ext hx
  have h2 : schemeHomOverComp ψ ht ⟨pullback.snd g g, pullback.condition.symm⟩ = y := Subtype.ext hy
  rw [h1, h2] at key
  exact key

theorem p12_mulMap : p12 g ≫ mulMap g LG = (Pab g LG).1 :=
  comp_mulMap_eq g LG (tGGG g) (p12 g) (Pa g) (Pb g) rfl rfl

theorem k1_mulMap : k1 g LG ≫ mulMap g LG = (Paby g LG).1 :=
  comp_mulMap_eq g LG (tGGG g) (k1 g LG) (Pa g) (Pby g LG) (k1_fst g LG) (k1_snd g LG)

theorem k2_mulMap : k2 g ≫ mulMap g LG = (Pby g LG).1 :=
  comp_mulMap_eq g LG (tGGG g) (k2 g) (Pb g) (Py g) (k2_fst g) (k2_snd g)

theorem k3_mulMap : k3 g LG ≫ mulMap g LG = (Paby g LG).1 := by
  rw [comp_mulMap_eq g LG (tGGG g) (k3 g LG) (Pab g LG) (Py g) (k3_fst g LG) (k3_snd g LG)]
  exact congrArg Subtype.val (Pab_y_eq_Paby g LG)

theorem k2_mulMap_eq_k1_snd : k2 g ≫ mulMap g LG = k1 g LG ≫ pullback.snd g g := by
  rw [k2_mulMap, k1_snd]

end TranslationForms

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)
variable (T : (pullback g g).Opens) (hT : IsAffineOpen T)

abbrev XT : Scheme.{u} := ↑(p12 g ⁻¹ᵁ T)

abbrev ιT : XT g T ⟶ GGG g := (p12 g ⁻¹ᵁ T).ι

abbrev gXT : XT g T ⟶ Spec (CommRingCat.of Γ(pullback g g, T)) := (p12 g ∣_ T) ≫ hT.isoSpec.hom

abbrev φ3 : XT g T ⟶ G := ιT g T ≫ p3 g

abbrev gGG : pullback g g ⟶ Spec (CommRingCat.of K) := pullback.fst g g ≫ g

abbrev baseT : Spec (CommRingCat.of Γ(pullback g g, T)) ⟶ Spec (CommRingCat.of K) :=
  let _ : Algebra K Γ(pullback g g, T) := (gGG g).sectionsAlgebra T
  Spec.map (CommRingCat.ofHom (algebraMap K Γ(pullback g g, T)))

lemma isoSpec_hom_baseT : hT.isoSpec.hom ≫ baseT g T = T.ι ≫ gGG g := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (gGG g) (isAffineOpen_top _) hT (le_top : T ≤ (gGG
    g) ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← IsAffineOpen.isoSpec_inv_ι] at h
  change hT.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (gGG g).appLE ⊤ T le_top).hom) = _
  rw [CommRingCat.ofHom_hom, Spec.map_comp, h, Category.assoc, Iso.hom_inv_id_assoc]

lemma φ3_comm : φ3 g T ≫ g = gXT g T hT ≫ baseT g T := by
  simp only [Category.assoc]
  rw [isoSpec_hom_baseT, ← Category.assoc (p12 g ∣_ T), morphismRestrict_ι, Category.assoc]
  exact congrArg (fun h => (p12 g ⁻¹ᵁ T).ι ≫ h)
    (pullback.condition (f := pullback.fst g g ≫ g) (g := g)).symm

lemma isPullback_φ3 : IsPullback (φ3 g T) (gXT g T hT) g (baseT g T) := by
  have P := (isPullback_morphismRestrict (p12 g) T).flip.paste_horiz
    (IsPullback.of_hasPullback (pullback.fst g g ≫ g) g).flip
  refine P.of_iso (Iso.refl _) (Iso.refl _) hT.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, isoSpec_hom_baseT]

lemma exists_θ3 [SmoothOfRelativeDimension d g] :
    let _ : Algebra K Γ(pullback g g, T) := (gGG g).sectionsAlgebra T
    ∃ θ : (Scheme.Modules.pullback (φ3 g T)).obj (g.topDifferentials d) ⟶ (gXT g T
      hT).topDifferentials d,
    IsIso θ ∧ ChartFormulas.ChartFormula g (gXT g T hT) (φ3 g T) d θ := by
  intro algT
  obtain ⟨θ, hθ⟩ := exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    g (gXT g T hT) (φ3 g T) (φ3_comm g T hT) d
  exact ⟨θ,
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
    g (gXT g T hT) (φ3 g T) (isPullback_φ3 g T hT) d θ hθ, hθ⟩

def θ3 [SmoothOfRelativeDimension d g] :
    let _ : Algebra K Γ(pullback g g, T) := (gGG g).sectionsAlgebra T
    (Scheme.Modules.pullback (φ3 g T)).obj (g.topDifferentials d) ⟶ (gXT g T hT).topDifferentials d
      :=
  (exists_θ3 g d T hT).choose

scoped instance [SmoothOfRelativeDimension d g] : IsIso (θ3 g d T hT) := (exists_θ3 g d T
  hT).choose_spec.1

lemma θ3_formula [SmoothOfRelativeDimension d g] :
    let _ : Algebra K Γ(pullback g g, T) := (gGG g).sectionsAlgebra T
    ChartFormulas.ChartFormula g (gXT g T hT) (φ3 g T) d (θ3 g d T hT) :=
  (exists_θ3 g d T hT).choose_spec.2

section kappa

variable (V : G.Opens) (r : pullback g g ⟶ G) (k : GGG g ⟶ pullback g g)
  (hk : k ≫ pullback.fst g g = p12 g ≫ r) (hTV : T ≤ r ⁻¹ᵁ V)

def κ : XT g T ⟶ XV g V :=
  IsOpenImmersion.lift (ιV g V) (ιT g T ≫ k) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change ((ιT g T ≫ k) ≫ pullback.fst g g).base x ∈ (V : Set G)
    rw [Category.assoc, hk, ← Category.assoc]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
    apply hTV
    change ((p12 g ⁻¹ᵁ T).ι ≫ p12 g).base x ∈ T
    exact x.2)

@[local simp] lemma κ_ιV : κ g T V r k hk hTV ≫ ιV g V = ιT g T ≫ k := IsOpenImmersion.lift_fac _ _
  _

lemma κ_φ₂ : κ g T V r k hk hTV ≫ φ₂ g V = ιT g T ≫ k ≫ pullback.snd g g := by
  change κ g T V r k hk hTV ≫ ιV g V ≫ pullback.snd g g = _
  rw [← Category.assoc, κ_ιV, Category.assoc]

lemma κ_φm : κ g T V r k hk hTV ≫ φm g LG V = ιT g T ≫ k ≫ mulMap g LG := by
  change κ g T V r k hk hTV ≫ ιV g V ≫ mulMap g LG = _
  rw [← Category.assoc, κ_ιV, Category.assoc]

lemma κ_fstRes : κ g T V r k hk hTV ≫ (pullback.fst g g ∣_ V) = (p12 g ∣_ T) ≫ r.resLE V T hTV := by
  rw [← cancel_mono V.ι]
  simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι]
  rw [← Category.assoc, κ_ιV, Category.assoc, hk, ← Category.assoc, ← Category.assoc,
    morphismRestrict_ι]

lemma κ_gXV (hV : IsAffineOpen V) :
    κ g T V r k hk hTV ≫ gXV g V hV = gXT g T hT ≫ Spec.map (r.appLE V T hTV) := by
  change κ g T V r k hk hTV ≫ (pullback.fst g g ∣_ V) ≫ hV.isoSpec.hom = ((p12 g ∣_ T) ≫
    hT.isoSpec.hom) ≫ _
  rw [← Category.assoc, κ_fstRes, Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom,
    IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_appLE]

end kappa

abbrev κ1 (V : G.Opens) (hTV : T ≤ pullback.fst g g ⁻¹ᵁ V) : XT g T ⟶ XV g V :=
  κ g T V (pullback.fst g g) (k1 g LG) (k1_fst g LG) hTV

abbrev κ2 (V₂ : G.Opens) (hTV₂ : T ≤ pullback.snd g g ⁻¹ᵁ V₂) : XT g T ⟶ XV g V₂ :=
  κ g T V₂ (pullback.snd g g) (k2 g) (k2_fst g) hTV₂

abbrev κ3 (V₃ : G.Opens) (hTV₃ : T ≤ mulMap g LG ⁻¹ᵁ V₃) : XT g T ⟶ XV g V₃ :=
  κ g T V₃ (mulMap g LG) (k3 g LG) (by rw [k3_fst, p12_mulMap]) hTV₃

section identities
variable (V V₂ V₃ : G.Opens) (hTV : T ≤ pullback.fst g g ⁻¹ᵁ V) (hTV₂ : T ≤ pullback.snd g g ⁻¹ᵁ V₂)
  (hTV₃ : T ≤ mulMap g LG ⁻¹ᵁ V₃)

lemma κ1_φm : κ1 g LG T V hTV ≫ φm g LG V = ιT g T ≫ (Paby g LG).1 := by
  rw [κ_φm, k1_mulMap]

lemma κ1_φ₂ : κ1 g LG T V hTV ≫ φ₂ g V = ιT g T ≫ (Pby g LG).1 := by
  rw [κ_φ₂, k1_snd]

lemma κ2_φm : κ2 g T V₂ hTV₂ ≫ φm g LG V₂ = ιT g T ≫ (Pby g LG).1 := by
  rw [κ_φm, k2_mulMap]

lemma κ2_φ₂ : κ2 g T V₂ hTV₂ ≫ φ₂ g V₂ = φ3 g T := by
  rw [κ_φ₂, k2_snd]

lemma κ3_φm : κ3 g LG T V₃ hTV₃ ≫ φm g LG V₃ = ιT g T ≫ (Paby g LG).1 := by
  rw [κ_φm, k3_mulMap]
lemma κ3_φ₂ : κ3 g LG T V₃ hTV₃ ≫ φ₂ g V₃ = φ3 g T := by
  rw [κ_φ₂, k3_snd]

end identities

section kappa2
variable (V : G.Opens) (r : pullback g g ⟶ G) (k : GGG g ⟶ pullback g g)
  (hk : k ≫ pullback.fst g g = p12 g ≫ r) (hTV : T ≤ r ⁻¹ᵁ V)

lemma κ_sK (hr : r ≫ g = pullback.fst g g ≫ g) :
    κ g T V r k hk hTV ≫ (ιV g V ≫ gGG g) = ιT g T ≫ tGGG g := by
  change κ g T V r k hk hTV ≫ (ιV g V ≫ pullback.fst g g ≫ g) = ιT g T ≫ p12 g ≫ pullback.fst g g ≫
    g
  rw [← Category.assoc, κ_ιV, Category.assoc, ← Category.assoc k, hk, Category.assoc, hr]

end kappa2

end TranslationForms

namespace SectionTowers

theorem of_comp_eq {A : Type u} [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (gY : Y ⟶ Spec (CommRingCat.of A)) (h : X ⟶ Spec (CommRingCat.of A)) (hh : f ≫ gY = h)
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ f ⁻¹ᵁ U) :
    let := gY.sectionsAlgebra U
    let := h.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (f.appLE U W hWU).hom.toAlgebra
    IsScalarTower A Γ(Y, U) Γ(X, W) := by
  intro algYU algXW algUW
  have hc : gY.constToPresheaf.app (op U) ≫ f.appLE U W hWU = h.constToPresheaf.app (op W) := by
    subst hh
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ gY.appLE ⊤ U le_top) ≫ f.appLE U W hWU =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (f ≫ gY).appLE ⊤ W le_top
    exact (Category.assoc _ _ _).trans
      (congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ a)
        (Scheme.Hom.appLE_comp_appLE f gY ⊤ U W
          (show U ≤ gY ⁻¹ᵁ ⊤ from le_top) hWU))
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => ?_)
  change (h.constToPresheaf.app (op W)).hom a = (f.appLE U W hWU).hom ((gY.constToPresheaf.app (op
    U)).hom a)
  rw [← hc]; rfl

theorem of_base {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {X : Scheme.{u}}
    (gX : X ⟶ Spec (CommRingCat.of B)) (h : X ⟶ Spec (CommRingCat.of A))
    (hh : h = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (W : X.Opens) :
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let _ : Algebra A Γ(X, W) := h.sectionsAlgebra W
    IsScalarTower A B Γ(X, W) := by
  intro algBW algAW
  have hc : CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op W) =
    h.constToPresheaf.app (op W) := by
    subst hh
    change CommRingCat.ofHom (algebraMap A B) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ gX.appLE
      ⊤ W le_top =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A
        B))).appLE ⊤ W le_top
    rw [← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ W le_top le_top]
    have h2 : (Spec.map (CommRingCat.ofHom (algebraMap A B))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap A B))).appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [h2, ← Category.assoc, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => ?_)
  change (h.constToPresheaf.app (op W)).hom a = (gX.constToPresheaf.app (op W)).hom (algebraMap A B
    a)
  rw [← hc]; rfl

theorem of_appLE {X Y Z : Scheme.{u}} (f : X ⟶ Y) (h' : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ h' = k)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (hVU : V ≤ h' ⁻¹ᵁ U) (hWV : W ≤ f ⁻¹ᵁ V) (hWU : W ≤ k
      ⁻¹ᵁ U) :
    let : Algebra Γ(Z, U) Γ(Y, V) := (h'.appLE U V hVU).hom.toAlgebra
    let : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
    let : Algebra Γ(Z, U) Γ(X, W) := (k.appLE U W hWU).hom.toAlgebra
    IsScalarTower Γ(Z, U) Γ(Y, V) Γ(X, W) := by
  intro algUV algVW algUW
  have hc : h'.appLE U V hVU ≫ f.appLE V W hWV = k.appLE U W hWU := by
    subst hk
    rw [Scheme.Hom.appLE_comp_appLE]
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => ?_)
  change (k.appLE U W hWU).hom a = (f.appLE V W hWV).hom ((h'.appLE U V hVU).hom a)
  rw [← hc]; rfl

theorem of_square {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ φ ⁻¹ᵁ U) :
    let := gY.sectionsAlgebra U
    let := gX.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
    let : Algebra A Γ(X, W) := ((φ.appLE U W hWU).hom.comp (algebraMap A Γ(Y, U))).toAlgebra
    IsScalarTower A B Γ(X, W) := by
  intro algYU algXW algUW algAW
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => ?_)
  change (φ.appLE U W hWU).hom ((gY.constToPresheaf.app (op U)).hom a) =
    (gX.constToPresheaf.app (op W)).hom (algebraMap A B a)
  exact SchemeTheory.DifferentialPullback.Locality.algebraMap_comm gY gX φ hφ U W hWU a

theorem of_towers (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S A] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S A] [IsScalarTower S A B] : IsScalarTower R S B :=
  IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A B, IsScalarTower.algebraMap_eq R S A, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq S A B])

end SectionTowers

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)

abbrev sXV (V : G.Opens) : XV g V ⟶ Spec (CommRingCat.of K) := ιV g V ≫ gGG g

lemma φ₂_g (V : G.Opens) : φ₂ g V ≫ g = sXV g V := by
  change ((pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.snd g g) ≫ g = (pullback.fst g g ⁻¹ᵁ V).ι ≫
    pullback.fst g g ≫ g
  rw [Category.assoc, ← pullback.condition]

lemma φm_g (V : G.Opens) : φm g LG V ≫ g = sXV g V := by
  change ((pullback.fst g g ⁻¹ᵁ V).ι ≫ mulMap g LG) ≫ g = (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.fst
    g g ≫ g
  rw [Category.assoc, mulMap_comp]

lemma sXV_eq (V : G.Opens) (hV : IsAffineOpen V) : sXV g V = gXV g V hV ≫ baseV g V := by
  rw [← φ₂_g, φ₂_comm g V hV]

section ratioV
variable [Smooth g] [SmoothOfRelativeDimension d g] (V : G.Opens) (hV : IsAffineOpen V)
  (ω : Γ(g.topDifferentials d, ⊤)) (hωf : Scheme.Modules.IsFrameOn ω ⊤)

abbrev sm : Γ((gXV g V hV).topDifferentials d, ⊤) :=
  (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω)

abbrev s2 : Γ((gXV g V hV).topDifferentials d, ⊤) :=
  (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω)

include hωf in
omit [Smooth g] in
lemma sm_frame : Scheme.Modules.IsFrameOn (sm g LG d V hV ω) ⊤ := by
  have h := (hωf.pullbackLocalSection (φm g LG V)).map_iso (asIso (θm g LG d V hV))
  exact h

include hωf in
omit [Smooth g] in
lemma s2_frame : Scheme.Modules.IsFrameOn (s2 g d V hV ω) ⊤ := by
  have h := (hωf.pullbackLocalSection (φ₂ g V)).map_iso (asIso (θ₂ g d V hV))
  exact h

include hωf in
omit [Smooth g] in
lemma exists_ρ : ∃ ρ : Γ(XV g V, ⊤), IsUnit ρ ∧ sm g LG d V hV ω = ρ • s2 g d V hV ω :=
  ChartFormulas.ratio _ _ (sm_frame g LG d V hV ω hωf) (s2_frame g d V hV ω hωf)

end ratioV

end TranslationForms

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)

section chartRatio
variable (V : G.Opens) (hV : IsAffineOpen V) [SmoothOfRelativeDimension d g]

lemma θm_formula : let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    ChartFormulas.ChartFormula g (gXV g V hV) (φm g LG V) d (θm g LG d V hV) :=
  (exists_θ g d V hV (φm g LG V) (φm_comm g LG V hV) (isPullback_φm g LG V hV)).choose_spec.2

lemma θ₂_formula : let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    ChartFormulas.ChartFormula g (gXV g V hV) (φ₂ g V) d (θ₂ g d V hV) :=
  (exists_θ g d V hV (φ₂ g V) (φ₂_comm g V hV) (isPullback_φ₂ g V hV)).choose_spec.2

theorem chart_ratio (ω : Γ(g.topDifferentials d, ⊤)) (ρ : Γ(XV g V, ⊤))
    (hρ : sm g LG d V hV ω = ρ • s2 g d V hV ω)
    (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
    (W : (XV g V).Opens) (hW : IsAffineOpen W) (hW' : W ≤ φ₂ g V ⁻¹ᵁ U') (hW'' : W ≤ φm g LG V ⁻¹ᵁ
      U'')
    (η' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
    (η'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U'')))
    (hη' : g.topToSections d U' η' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (hη'' : g.topToSections d U'' η'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
    let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
    let _ : Algebra Γ(G, V) Γ(XV g V, W) := (gXV g V hV).sectionsAlgebra W
    let : Algebra Γ(G, U') Γ(XV g V, W) := ((φ₂ g V).appLE U' W hW').hom.toAlgebra
    let : Algebra Γ(G, U'') Γ(XV g V, W) := ((φm g LG V).appLE U'' W hW'').hom.toAlgebra
    ∀ [Algebra K Γ(XV g V, W)] [IsScalarTower K Γ(G, V) Γ(XV g V, W)]
      [IsScalarTower K Γ(G, U') Γ(XV g V, W)] [IsScalarTower K Γ(G, U'') Γ(XV g V, W)],
      TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(XV g V, W) d η'' =
        (XV g V).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ •
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(XV g V, W) d η' := by
  intro algV algU' algU'' algW algU'W algU''W _ _ _ _
  have e1 := ChartFormulas.chart_formula_top g (gXV g V hV) (φm g LG V) d (θm g LG d V hV)
    (θm_formula g LG d V hV)
    ω U'' hU'' W hW hW'' η'' hη''
  have e2 := ChartFormulas.chart_formula_top g (gXV g V hV) (φ₂ g V) d (θ₂ g d V hV) (θ₂_formula g d
    V hV)
    ω U' hU' W hW hW' η' hη'
  apply ((gXV g V hV).topToSections_bijective_of_isAffineOpen d hW).1
  have hs : (gXV g V hV).topToSections d W ((XV g V).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ •
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(XV g V, W) d η') =
      (XV g V).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ •
        (gXV g V hV).topToSections d W (TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(XV g V, W) d
          η') :=
    ChartFormulas.topToSections_smul' (gXV g V hV) d W _ _
  rw [hs, ← e1, ← e2]
  change ((gXV g V hV).topDifferentials d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (sm g LG d V
    hV ω) =
    (XV g V).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ •
      ((gXV g V hV).topDifferentials d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s2 g d V hV ω)
  rw [hρ, Scheme.Modules.map_smul]

end chartRatio

end TranslationForms

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)

lemma sXT_eq (T : (pullback g g).Opens) (hT : IsAffineOpen T) : ιT g T ≫ tGGG g = gXT g T hT ≫ baseT
  g T := by
  change (p12 g ⁻¹ᵁ T).ι ≫ p12 g ≫ pullback.fst g g ≫ g = ((p12 g ∣_ T) ≫ hT.isoSpec.hom) ≫ baseT g
    T
  rw [Category.assoc, isoSpec_hom_baseT, ← Category.assoc (p12 g ∣_ T), morphismRestrict_ι,
    Category.assoc]

lemma Paby_g (T : (pullback g g).Opens) : (ιT g T ≫ (Paby g LG).1) ≫ g = ιT g T ≫ tGGG g := by
  rw [Category.assoc, (Paby g LG).2]
lemma Pby_g (T : (pullback g g).Opens) : (ιT g T ≫ (Pby g LG).1) ≫ g = ιT g T ≫ tGGG g := by
  rw [Category.assoc, (Pby g LG).2]
lemma φ3_g (T : (pullback g g).Opens) : φ3 g T ≫ g = ιT g T ≫ tGGG g := by
  change ((p12 g ⁻¹ᵁ T).ι ≫ p3 g) ≫ g = (p12 g ⁻¹ᵁ T).ι ≫ p12 g ≫ pullback.fst g g ≫ g
  rw [Category.assoc]
  exact congrArg (fun h => (p12 g ⁻¹ᵁ T).ι ≫ h) (pullback.condition (f := pullback.fst g g ≫ g) (g
    := g)).symm

section cocycle
variable [Smooth g] [SmoothOfRelativeDimension d g]

omit [Smooth g] in
theorem cocycle_chart
    (ω : Γ(g.topDifferentials d, ⊤)) (hωf : Scheme.Modules.IsFrameOn ω ⊤)
    (V V₂ V₃ U₂ U₃ Ue : G.Opens) (hV : IsAffineOpen V) (hV₂ : IsAffineOpen V₂) (hV₃ : IsAffineOpen
      V₃)
    (hU₂ : IsAffineOpen U₂) (hU₃ : IsAffineOpen U₃) (hUe : IsAffineOpen Ue)
    (T : (pullback g g).Opens) (hT : IsAffineOpen T) (hTV : T ≤ pullback.fst g g ⁻¹ᵁ V)
    (hTV₂ : T ≤ pullback.snd g g ⁻¹ᵁ V₂) (hTV₃ : T ≤ mulMap g LG ⁻¹ᵁ V₃)
    (ρ₁ : Γ(XV g V, ⊤)) (hρ₁ : sm g LG d V hV ω = ρ₁ • s2 g d V hV ω)
    (ρ₂ : Γ(XV g V₂, ⊤)) (hρ₂ : sm g LG d V₂ hV₂ ω = ρ₂ • s2 g d V₂ hV₂ ω)
    (ρ₃ : Γ(XV g V₃, ⊤)) (hρ₃ : sm g LG d V₃ hV₃ ω = ρ₃ • s2 g d V₃ hV₃ ω)
    (η₂ : ⋀[Γ(G, U₂)]^d (g.kaehlerPresheaf.obj (op U₂)))
    (hη₂ : g.topToSections d U₂ η₂ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (η₃ : ⋀[Γ(G, U₃)]^d (g.kaehlerPresheaf.obj (op U₃)))
    (hη₃ : g.topToSections d U₃ η₃ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (ηe : ⋀[Γ(G, Ue)]^d (g.kaehlerPresheaf.obj (op Ue)))
    (hηe : g.topToSections d Ue ηe = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (W₁ : (XV g V).Opens) (hW₁ : IsAffineOpen W₁) (hW₁a : W₁ ≤ φ₂ g V ⁻¹ᵁ U₂) (hW₁b : W₁ ≤ φm g LG V
      ⁻¹ᵁ U₃)
    (W₂ : (XV g V₂).Opens) (hW₂ : IsAffineOpen W₂) (hW₂a : W₂ ≤ φ₂ g V₂ ⁻¹ᵁ Ue) (hW₂b : W₂ ≤ φm g LG
      V₂ ⁻¹ᵁ U₂)
    (W₃ : (XV g V₃).Opens) (hW₃ : IsAffineOpen W₃) (hW₃a : W₃ ≤ φ₂ g V₃ ⁻¹ᵁ Ue) (hW₃b : W₃ ≤ φm g LG
      V₃ ⁻¹ᵁ U₃)
    (W : (XT g T).Opens) (hW : IsAffineOpen W)
    (hWW₁ : W ≤ κ1 g LG T V hTV ⁻¹ᵁ W₁) (hWW₂ : W ≤ κ2 g T V₂ hTV₂ ⁻¹ᵁ W₂) (hWW₃ : W ≤ κ3 g LG T V₃
      hTV₃ ⁻¹ᵁ W₃)
    (hWU₂ : W ≤ (ιT g T ≫ (Pby g LG).1) ⁻¹ᵁ U₂) (hWU₃ : W ≤ (ιT g T ≫ (Paby g LG).1) ⁻¹ᵁ U₃)
    (hWUe : W ≤ φ3 g T ⁻¹ᵁ Ue) :
    (κ3 g LG T V₃ hTV₃).appLE W₃ W hWW₃ ((XV g V₃).presheaf.map (homOfLE (le_top : W₃ ≤ ⊤)).op ρ₃) =
      (κ1 g LG T V hTV).appLE W₁ W hWW₁ ((XV g V).presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op ρ₁) *
      (κ2 g T V₂ hTV₂).appLE W₂ W hWW₂ ((XV g V₂).presheaf.map (homOfLE (le_top : W₂ ≤ ⊤)).op ρ₂) :=
        by
  let aKV : Algebra K Γ(G, V) := g.sectionsAlgebra V
  let aKV₂ : Algebra K Γ(G, V₂) := g.sectionsAlgebra V₂
  let aKV₃ : Algebra K Γ(G, V₃) := g.sectionsAlgebra V₃
  let aKU₂ : Algebra K Γ(G, U₂) := g.sectionsAlgebra U₂
  let aKU₃ : Algebra K Γ(G, U₃) := g.sectionsAlgebra U₃
  let aKUe : Algebra K Γ(G, Ue) := g.sectionsAlgebra Ue
  let aKT : Algebra K Γ(pullback g g, T) := (gGG g).sectionsAlgebra T
  let aVT : Algebra Γ(G, V) Γ(pullback g g, T) := ((pullback.fst g g).appLE V T hTV).hom.toAlgebra
  let aV₂T : Algebra Γ(G, V₂) Γ(pullback g g, T) := ((pullback.snd g g).appLE V₂ T
    hTV₂).hom.toAlgebra
  let aV₃T : Algebra Γ(G, V₃) Γ(pullback g g, T) := ((mulMap g LG).appLE V₃ T hTV₃).hom.toAlgebra
  let aVW₁ : Algebra Γ(G, V) Γ(XV g V, W₁) := (gXV g V hV).sectionsAlgebra W₁
  let aV₂W₂ : Algebra Γ(G, V₂) Γ(XV g V₂, W₂) := (gXV g V₂ hV₂).sectionsAlgebra W₂
  let aV₃W₃ : Algebra Γ(G, V₃) Γ(XV g V₃, W₃) := (gXV g V₃ hV₃).sectionsAlgebra W₃
  let aKW₁ : Algebra K Γ(XV g V, W₁) := (sXV g V).sectionsAlgebra W₁
  let aKW₂ : Algebra K Γ(XV g V₂, W₂) := (sXV g V₂).sectionsAlgebra W₂
  let aKW₃ : Algebra K Γ(XV g V₃, W₃) := (sXV g V₃).sectionsAlgebra W₃
  let aU₂W₁ : Algebra Γ(G, U₂) Γ(XV g V, W₁) := ((φ₂ g V).appLE U₂ W₁ hW₁a).hom.toAlgebra
  let aU₃W₁ : Algebra Γ(G, U₃) Γ(XV g V, W₁) := ((φm g LG V).appLE U₃ W₁ hW₁b).hom.toAlgebra
  let aUeW₂ : Algebra Γ(G, Ue) Γ(XV g V₂, W₂) := ((φ₂ g V₂).appLE Ue W₂ hW₂a).hom.toAlgebra
  let aU₂W₂ : Algebra Γ(G, U₂) Γ(XV g V₂, W₂) := ((φm g LG V₂).appLE U₂ W₂ hW₂b).hom.toAlgebra
  let aUeW₃ : Algebra Γ(G, Ue) Γ(XV g V₃, W₃) := ((φ₂ g V₃).appLE Ue W₃ hW₃a).hom.toAlgebra
  let aU₃W₃ : Algebra Γ(G, U₃) Γ(XV g V₃, W₃) := ((φm g LG V₃).appLE U₃ W₃ hW₃b).hom.toAlgebra
  let aTW : Algebra Γ(pullback g g, T) Γ(XT g T, W) := (gXT g T hT).sectionsAlgebra W
  let aKW : Algebra K Γ(XT g T, W) := (ιT g T ≫ tGGG g).sectionsAlgebra W
  let aW₁W : Algebra Γ(XV g V, W₁) Γ(XT g T, W) := ((κ1 g LG T V hTV).appLE W₁ W hWW₁).hom.toAlgebra
  let aW₂W : Algebra Γ(XV g V₂, W₂) Γ(XT g T, W) := ((κ2 g T V₂ hTV₂).appLE W₂ W hWW₂).hom.toAlgebra
  let aW₃W : Algebra Γ(XV g V₃, W₃) Γ(XT g T, W) := ((κ3 g LG T V₃ hTV₃).appLE W₃ W
    hWW₃).hom.toAlgebra
  let aU₂W : Algebra Γ(G, U₂) Γ(XT g T, W) := ((ιT g T ≫ (Pby g LG).1).appLE U₂ W
    hWU₂).hom.toAlgebra
  let aU₃W : Algebra Γ(G, U₃) Γ(XT g T, W) := ((ιT g T ≫ (Paby g LG).1).appLE U₃ W
    hWU₃).hom.toAlgebra
  let aUeW : Algebra Γ(G, Ue) Γ(XT g T, W) := ((φ3 g T).appLE Ue W hWUe).hom.toAlgebra
  let aVW : Algebra Γ(G, V) Γ(XT g T, W) :=
    (((κ1 g LG T V hTV).appLE W₁ W hWW₁).hom.comp (algebraMap Γ(G, V) Γ(XV g V, W₁))).toAlgebra
  let aV₂W : Algebra Γ(G, V₂) Γ(XT g T, W) :=
    (((κ2 g T V₂ hTV₂).appLE W₂ W hWW₂).hom.comp (algebraMap Γ(G, V₂) Γ(XV g V₂, W₂))).toAlgebra
  let aV₃W : Algebra Γ(G, V₃) Γ(XT g T, W) :=
    (((κ3 g LG T V₃ hTV₃).appLE W₃ W hWW₃).hom.comp (algebraMap Γ(G, V₃) Γ(XV g V₃, W₃))).toAlgebra
  have : IsScalarTower K Γ(G, V) Γ(pullback g g, T) :=
    SectionTowers.of_comp_eq (pullback.fst g g) g (gGG g) rfl V T hTV
  have : IsScalarTower K Γ(G, V₂) Γ(pullback g g, T) :=
    SectionTowers.of_comp_eq (pullback.snd g g) g (gGG g) pullback.condition.symm V₂ T hTV₂
  have : IsScalarTower K Γ(G, V₃) Γ(pullback g g, T) :=
    SectionTowers.of_comp_eq (mulMap g LG) g (gGG g) (mulMap_comp g LG) V₃ T hTV₃
  have towerU₂W₁ : IsScalarTower K Γ(G, U₂) Γ(XV g V, W₁) :=
    SectionTowers.of_comp_eq (φ₂ g V) g (sXV g V)
    (φ₂_g g V) U₂ W₁ hW₁a
  have towerU₃W₁ : IsScalarTower K Γ(G, U₃) Γ(XV g V, W₁) :=
    SectionTowers.of_comp_eq (φm g LG V) g (sXV g V) (φm_g g LG V) U₃ W₁ hW₁b
  have towerVW₁ : IsScalarTower K Γ(G, V) Γ(XV g V, W₁) :=
    SectionTowers.of_base (gXV g V hV) (sXV g V)
    (sXV_eq g V hV) W₁
  have towerUeW₂ : IsScalarTower K Γ(G, Ue) Γ(XV g V₂, W₂) :=
    SectionTowers.of_comp_eq (φ₂ g V₂) g (sXV g V₂) (φ₂_g g V₂) Ue W₂ hW₂a
  have towerU₂W₂ : IsScalarTower K Γ(G, U₂) Γ(XV g V₂, W₂) :=
    SectionTowers.of_comp_eq (φm g LG V₂) g (sXV g V₂) (φm_g g LG V₂) U₂ W₂ hW₂b
  have towerV₂W₂ : IsScalarTower K Γ(G, V₂) Γ(XV g V₂, W₂) :=
    SectionTowers.of_base (gXV g V₂ hV₂) (sXV g V₂) (sXV_eq g V₂ hV₂) W₂
  have towerUeW₃ : IsScalarTower K Γ(G, Ue) Γ(XV g V₃, W₃) :=
    SectionTowers.of_comp_eq (φ₂ g V₃) g (sXV g V₃) (φ₂_g g V₃) Ue W₃ hW₃a
  have towerU₃W₃ : IsScalarTower K Γ(G, U₃) Γ(XV g V₃, W₃) :=
    SectionTowers.of_comp_eq (φm g LG V₃) g (sXV g V₃) (φm_g g LG V₃) U₃ W₃ hW₃b
  have towerV₃W₃ : IsScalarTower K Γ(G, V₃) Γ(XV g V₃, W₃) :=
    SectionTowers.of_base (gXV g V₃ hV₃) (sXV g V₃) (sXV_eq g V₃ hV₃) W₃
  have : IsScalarTower K Γ(pullback g g, T) Γ(XT g T, W) :=
    SectionTowers.of_base (gXT g T hT) (ιT g T ≫ tGGG g) (sXT_eq g T hT) W
  have : IsScalarTower K Γ(G, U₂) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (ιT g T ≫ (Pby g LG).1) g (ιT g T ≫ tGGG g) (Pby_g g LG T) U₂ W hWU₂
  have : IsScalarTower K Γ(G, U₃) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (ιT g T ≫ (Paby g LG).1) g (ιT g T ≫ tGGG g) (Paby_g g LG T) U₃ W hWU₃
  have : IsScalarTower K Γ(G, Ue) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (φ3 g T) g (ιT g T ≫ tGGG g) (φ3_g g T) Ue W hWUe
  have : IsScalarTower Γ(G, U₃) Γ(XV g V, W₁) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ1 g LG T V hTV) (φm g LG V) (ιT g T ≫ (Paby g LG).1) (κ1_φm g LG T V
      hTV) U₃ W₁ W hW₁b hWW₁ hWU₃
  have : IsScalarTower Γ(G, U₂) Γ(XV g V, W₁) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ1 g LG T V hTV) (φ₂ g V) (ιT g T ≫ (Pby g LG).1) (κ1_φ₂ g LG T V hTV)
      U₂ W₁ W hW₁a hWW₁ hWU₂
  have : IsScalarTower Γ(G, U₂) Γ(XV g V₂, W₂) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ2 g T V₂ hTV₂) (φm g LG V₂) (ιT g T ≫ (Pby g LG).1) (κ2_φm g LG T V₂
      hTV₂) U₂ W₂ W hW₂b hWW₂ hWU₂
  have : IsScalarTower Γ(G, Ue) Γ(XV g V₂, W₂) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ2 g T V₂ hTV₂) (φ₂ g V₂) (φ3 g T) (κ2_φ₂ g T V₂ hTV₂) Ue W₂ W hW₂a hWW₂
      hWUe
  have : IsScalarTower Γ(G, U₃) Γ(XV g V₃, W₃) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ3 g LG T V₃ hTV₃) (φm g LG V₃) (ιT g T ≫ (Paby g LG).1) (κ3_φm g LG T
      V₃ hTV₃) U₃ W₃ W hW₃b hWW₃ hWU₃
  have : IsScalarTower Γ(G, Ue) Γ(XV g V₃, W₃) Γ(XT g T, W) :=
    SectionTowers.of_appLE (κ3 g LG T V₃ hTV₃) (φ₂ g V₃) (φ3 g T) (κ3_φ₂ g LG T V₃ hTV₃) Ue W₃ W
      hW₃a hWW₃ hWUe
  have : IsScalarTower Γ(G, V) Γ(XV g V, W₁) Γ(XT g T, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(G, V₂) Γ(XV g V₂, W₂) Γ(XT g T, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(G, V₃) Γ(XV g V₃, W₃) Γ(XT g T, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(G, V) Γ(pullback g g, T) Γ(XT g T, W) :=
    SectionTowers.of_square (gXV g V hV) (gXT g T hT) (κ1 g LG T V hTV) (κ_gXV g T hT V _ _ _ hTV
      hV) W₁ W hWW₁
  have : IsScalarTower Γ(G, V₂) Γ(pullback g g, T) Γ(XT g T, W) :=
    SectionTowers.of_square (gXV g V₂ hV₂) (gXT g T hT) (κ2 g T V₂ hTV₂) (κ_gXV g T hT V₂ _ _ _ hTV₂
      hV₂) W₂ W hWW₂
  have : IsScalarTower Γ(G, V₃) Γ(pullback g g, T) Γ(XT g T, W) :=
    SectionTowers.of_square (gXV g V₃ hV₃) (gXT g T hT) (κ3 g LG T V₃ hTV₃) (κ_gXV g T hT V₃ _ _ _
      hTV₃ hV₃) W₃ W hWW₃
  have : IsScalarTower K Γ(XV g V, W₁) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (κ1 g LG T V hTV) (sXV g V) (ιT g T ≫ tGGG g) (κ_sK g T V _ _ _ hTV
      rfl) W₁ W hWW₁
  have : IsScalarTower K Γ(XV g V₂, W₂) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (κ2 g T V₂ hTV₂) (sXV g V₂) (ιT g T ≫ tGGG g) (κ_sK g T V₂ _ _ _ hTV₂
      pullback.condition.symm)
      W₂ W hWW₂
  have : IsScalarTower K Γ(XV g V₃, W₃) Γ(XT g T, W) :=
    SectionTowers.of_comp_eq (κ3 g LG T V₃ hTV₃) (sXV g V₃) (ιT g T ≫ tGGG g) (κ_sK g T V₃ _ _ _
      hTV₃ (mulMap_comp g LG))
      W₃ W hWW₃
  have : IsScalarTower K Γ(G, V) Γ(XT g T, W) := SectionTowers.of_towers K Γ(G, V) Γ(XV g V, W₁)
    Γ(XT g T, W)
  have : IsScalarTower K Γ(G, V₂) Γ(XT g T, W) := SectionTowers.of_towers K Γ(G, V₂) Γ(XV g V₂, W₂)
    Γ(XT g T, W)
  have : IsScalarTower K Γ(G, V₃) Γ(XT g T, W) := SectionTowers.of_towers K Γ(G, V₃) Γ(XV g V₃, W₃)
    Γ(XT g T, W)
  have h₁ := chart_ratio g LG d V hV ω ρ₁ hρ₁ U₂ U₃ hU₂ hU₃ W₁ hW₁ hW₁a hW₁b η₂ η₃ hη₂ hη₃
  have t₁ := FormScalars.ratio_transport
    (aR₁O₂ := aKW₁) (towerO₁ := towerU₃W₁) (towerP₁ := towerU₂W₁) (towerR₂ := towerVW₁)
    K Γ(G, V) Γ(pullback g g, T) Γ(G, U₃) Γ(G, U₂) Γ(XV g V,
    W₁) Γ(XT g T, W)
    d η₃ η₂ _ h₁
  have h₂ := chart_ratio g LG d V₂ hV₂ ω ρ₂ hρ₂ Ue U₂ hUe hU₂ W₂ hW₂ hW₂a hW₂b ηe η₂ hηe hη₂
  have t₂ := FormScalars.ratio_transport
    (aR₁O₂ := aKW₂) (towerO₁ := towerU₂W₂) (towerP₁ := towerUeW₂) (towerR₂ := towerV₂W₂)
    K Γ(G, V₂) Γ(pullback g g, T) Γ(G, U₂) Γ(G, Ue) Γ(XV g V₂,
    W₂) Γ(XT g T, W)
    d η₂ ηe _ h₂
  have h₃ := chart_ratio g LG d V₃ hV₃ ω ρ₃ hρ₃ Ue U₃ hUe hU₃ W₃ hW₃ hW₃a hW₃b ηe η₃ hηe hη₃
  have t₃ := FormScalars.ratio_transport
    (aR₁O₂ := aKW₃) (towerO₁ := towerU₃W₃) (towerP₁ := towerUeW₃) (towerR₂ := towerV₃W₃)
    K Γ(G, V₃) Γ(pullback g g, T) Γ(G, U₃) Γ(G, Ue) Γ(XV g V₃,
    W₃) Γ(XT g T, W)
    d η₃ ηe _ h₃
  have inj := ((AlgebraicGeometry.Scheme.Hom.bijective_smul_topFormMap_of_isFrameOn_of_isPullback g
    (gXT g T hT)
    (φ3 g T) (isPullback_φ3 g T hT) d Ue hUe ((g.topDifferentials d).presheaf.map (homOfLE
      le_top).op ω)
    ((hωf.map (homOfLE le_top)).mono le_top) ηe hηe W hW hWUe)).1
  have c := FormScalars.cocycle_of_smul (C := Γ(XT g T, W)) (M := ⋀[Γ(XT g T, W)]^d (Ω[Γ(XT g T,
    W)⁄Γ(pullback g g, T)]))
    _ _ _ inj _ _ _ t₁ t₂ t₃
  exact c

end cocycle

end TranslationForms

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g)

abbrev σ3 : pullback g g ⟶ GGG g :=
  pullback.lift (𝟙 _) (gGG g ≫ e₀ g LG)
    (by rw [Category.id_comp, Category.assoc, (LG.one (𝟙 _)).2, Category.comp_id])

@[local simp] lemma σ3_p12 : σ3 g LG ≫ p12 g = 𝟙 _ := pullback.lift_fst _ _ _
@[local simp] lemma σ3_p3 : σ3 g LG ≫ p3 g = gGG g ≫ e₀ g LG := pullback.lift_snd _ _ _

lemma σ3_tGGG : σ3 g LG ≫ tGGG g = gGG g := by
  change σ3 g LG ≫ p12 g ≫ pullback.fst g g ≫ g = pullback.fst g g ≫ g
  rw [← Category.assoc, σ3_p12, Category.id_comp]

lemma comp_mul_val {Z : Scheme.{u}} (ψ : Z ⟶ GGG g) (t' : Z ⟶ Spec (CommRingCat.of K)) (ht : ψ ≫
  tGGG g = t')
    (x y : SchemeHomOver (tGGG g) g) :
    ψ ≫ (LG.mul (tGGG g) x y).1 = (LG.mul t' (schemeHomOverComp ψ ht x) (schemeHomOverComp ψ ht
      y)).1 :=
  congrArg Subtype.val (LG.mul_natural (tGGG g) t' ψ ht x y)

lemma σ3_Pa : schemeHomOverComp (σ3 g LG) (σ3_tGGG g LG) (Pa g) = ⟨pullback.fst g g, rfl⟩ :=
  Subtype.ext (by
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Pa_val, ← Category.assoc,
      σ3_p12, Category.id_comp])

lemma σ3_Pb : schemeHomOverComp (σ3 g LG) (σ3_tGGG g LG) (Pb g) = ⟨pullback.snd g g,
  pullback.condition.symm⟩ :=
  Subtype.ext (by
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Pb_val, ← Category.assoc,
      σ3_p12, Category.id_comp])

lemma σ3_Py : schemeHomOverComp (σ3 g LG) (σ3_tGGG g LG) (Py g) = LG.one (gGG g) := by
  refine Subtype.ext ?_
  rw [GoodReductionJacobian.schemeHomOverComp_coe, Py_val, σ3_p3]
  exact congrArg Subtype.val (LG.one_natural (𝟙 _) (gGG g) (gGG g) (Category.comp_id _))

theorem σ3_k1 : σ3 g LG ≫ k1 g LG = 𝟙 (pullback g g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, k1_fst, ← Category.assoc, σ3_p12]
  · rw [Category.assoc, k1_snd, Category.id_comp]
    change σ3 g LG ≫ (LG.mul (tGGG g) (Pb g) (Py g)).1 = pullback.snd g g
    rw [comp_mul_val g LG (σ3 g LG) (gGG g) (σ3_tGGG g LG), σ3_Pb, σ3_Py, LG.mul_one]

theorem σ3_k2 : σ3 g LG ≫ k2 g = pullback.snd g g ≫ σ g LG := by
  apply pullback.hom_ext
  · rw [Category.assoc, k2_fst, ← Category.assoc, σ3_p12, Category.id_comp, Category.assoc,
    pullback.lift_fst,
      Category.comp_id]
  · rw [Category.assoc, k2_snd, σ3_p3, Category.assoc (pullback.snd g g), pullback.lift_snd,
      ← Category.assoc (pullback.snd g g), ← pullback.condition]

theorem σ3_k3 : σ3 g LG ≫ k3 g LG = mulMap g LG ≫ σ g LG := by
  apply pullback.hom_ext
  · rw [Category.assoc, k3_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
    change σ3 g LG ≫ (LG.mul (tGGG g) (Pa g) (Pb g)).1 = mulMap g LG
    rw [comp_mul_val g LG (σ3 g LG) (gGG g) (σ3_tGGG g LG), σ3_Pa, σ3_Pb]
  · rw [Category.assoc, k3_snd, σ3_p3, Category.assoc (mulMap g LG), pullback.lift_snd,
      ← Category.assoc (mulMap g LG), mulMap_comp]

theorem σV_ιV (V : G.Opens) : σV g LG V ≫ ιV g V = V.ι ≫ σ g LG := by
  symm
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst]
    change V.ι ≫ 𝟙 G = σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.fst g g
    rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd]
    change V.ι ≫ g ≫ e₀ g LG = σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.snd g g
    rw [← Category.assoc (σV g LG V), IsOpenImmersion.lift_fac, pullback.lift_snd, ← Category.assoc,
      ← eV_eq]

variable (T T' : (pullback g g).Opens) (hT' : T' ≤ T)

def ψT : (↑T' : Scheme.{u}) ⟶ XT g T :=
  IsOpenImmersion.lift (ιT g T) (T'.ι ≫ σ3 g LG) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change ((T'.ι ≫ σ3 g LG) ≫ p12 g).base x ∈ (T : Set _)
    rw [Category.assoc, σ3_p12, Category.comp_id]
    exact hT' x.2)

@[local simp] lemma ψT_ιT : ψT g LG T T' hT' ≫ ιT g T = T'.ι ≫ σ3 g LG := IsOpenImmersion.lift_fac
  _ _ _

theorem ψT_κ1 (V : G.Opens) (hTV : T ≤ pullback.fst g g ⁻¹ᵁ V) :
    ψT g LG T T' hT' ≫ κ1 g LG T V hTV = (pullback g g).homOfLE (hT'.trans hTV) := by
  rw [← cancel_mono (ιV g V), Category.assoc, κ_ιV, ← Category.assoc, ψT_ιT, Category.assoc, σ3_k1,
    Category.comp_id]
  exact (Scheme.homOfLE_ι _ _).symm

theorem ψT_κ2 (V₂ : G.Opens) (hTV₂ : T ≤ pullback.snd g g ⁻¹ᵁ V₂) :
    ψT g LG T T' hT' ≫ κ2 g T V₂ hTV₂ = (pullback.snd g g).resLE V₂ T' (hT'.trans hTV₂) ≫ σV g LG V₂
      := by
  rw [← cancel_mono (ιV g V₂), Category.assoc, κ_ιV, ← Category.assoc, ψT_ιT, Category.assoc, σ3_k2,
    Category.assoc, σV_ιV]
  simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι]

theorem ψT_κ3 (V₃ : G.Opens) (hTV₃ : T ≤ mulMap g LG ⁻¹ᵁ V₃) :
    ψT g LG T T' hT' ≫ κ3 g LG T V₃ hTV₃ = (mulMap g LG).resLE V₃ T' (hT'.trans hTV₃) ≫ σV g LG V₃
      := by
  rw [← cancel_mono (ιV g V₃), Category.assoc, κ_ιV, ← Category.assoc, ψT_ιT, Category.assoc, σ3_k3,
    Category.assoc, σV_ιV]
  simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι]

end TranslationForms

namespace SectionMaps

theorem appLE_map_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (O : X.Opens) (h : O ≤ f ⁻¹ᵁ U)
    (x : Γ(Y, ⊤)) :
    f.appLE U O h (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) =
      X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (f.appTop x) := by
  have hm : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ f.appLE U O h =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE]; rfl
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hm]

theorem appLE_appLE {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens) (W :
  X.Opens)
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ (f ≫ g) ⁻¹ᵁ U) (x : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ x) = (f ≫ g).appLE U W e₃ x := by
  have := congrArg (fun k => (k : Γ(Z, U) ⟶ Γ(X, W)).hom x) (Scheme.Hom.appLE_comp_appLE f g U V W
    e₁ e₂)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  exact this

theorem appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (W : X.Opens)
    (e : W ≤ f ⁻¹ᵁ U) (e' : W ≤ f' ⁻¹ᵁ U) (x : Γ(Y, U)) : f.appLE U W e x = f'.appLE U W e' x := by
  subst hf; rfl

theorem comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

end SectionMaps

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)

section asm
variable [Smooth g] [SmoothOfRelativeDimension d g]

omit [Smooth g] in
lemma exists_affine_unit : ∃ (Ue : G.Opens), IsAffineOpen Ue ∧ ∀ p : Spec (CommRingCat.of K), (e₀ g
  LG).base p ∈ Ue := by
  obtain ⟨_, ⟨Ue, hUe, rfl⟩, hx, -⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((e₀ g LG).base (show Spec (CommRingCat.of K) from IsLocalRing.closedPoint K)))
      isOpen_univ
  refine ⟨Ue, hUe, fun p => ?_⟩
  have : p = (show Spec (CommRingCat.of K) from IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  rw [this]; exact hx

omit [Smooth g] in
theorem ρ_eq_one
    (hB : ∃ lam : Γ(Spec (CommRingCat.of K), ⊤), IsUnit lam ∧
      ∀ (V : G.Opens) (hV : IsAffineOpen V) (ρ : Γ(XV g V, ⊤)),
        (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) (ωglob' g LG d)) =
          ρ • (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) (ωglob' g LG d)) →
        (σV g LG V).appTop ρ = (V.ι ≫ g).appTop lam)
    (V : G.Opens) (hV : IsAffineOpen V) (ρ : Γ(XV g V, ⊤))
    (hρ : sm g LG d V hV (ωglob' g LG d) = ρ • s2 g d V hV (ωglob' g LG d)) : ρ = 1 := by
  set ω := ωglob' g LG d with hωdef
  have hωf : Scheme.Modules.IsFrameOn ω ⊤ := ωglob'_frame g LG d
  obtain ⟨lam, hlam, hB⟩ := hB
  suffices hloc : ∀ z : XV g V, ∃ (O : (XV g V).Opens), z ∈ O ∧
      (XV g V).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op ρ = 1 by
    choose O hO using hloc
    refine (XV g V).sheaf.eq_of_locally_eq' O ⊤ (fun z => homOfLE le_top)
      (fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨z, (hO z).1⟩) ρ 1 (fun z => ?_)
    rw [map_one]; exact (hO z).2
  intro z
  set z' : ↥(pullback g g) := (ιV g V).base z with hz'
  have hz'V : z' ∈ pullback.fst g g ⁻¹ᵁ V := z.2
  obtain ⟨Ue, hUe, hUe₀⟩ := exists_affine_unit g LG
  obtain ⟨_, ⟨V₂, hV₂, rfl⟩, hbV₂, -⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.snd g g).base z')) isOpen_univ
  obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hbU₂, -⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.snd g g).base z')) isOpen_univ
  obtain ⟨_, ⟨V₃, hV₃, rfl⟩, hcV₃, -⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((mulMap g LG).base z')) isOpen_univ
  obtain ⟨_, ⟨U₃, hU₃, rfl⟩, hcU₃, -⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((mulMap g LG).base z')) isOpen_univ
  obtain ⟨_, ⟨T, hT, rfl⟩, hzT, hTle⟩ := (pullback g
    g).isBasis_affineOpens.exists_subset_of_mem_open
    (show z' ∈ (pullback.fst g g ⁻¹ᵁ V ⊓ pullback.snd g g ⁻¹ᵁ V₂ ⊓ mulMap g LG ⁻¹ᵁ V₃ : (pullback g
      g).Opens) from
      ⟨⟨hz'V, hbV₂⟩, hcV₃⟩) (pullback.fst g g ⁻¹ᵁ V ⊓ pullback.snd g g ⁻¹ᵁ V₂ ⊓ mulMap g LG ⁻¹ᵁ
        V₃).isOpen
  have hTV : T ≤ pullback.fst g g ⁻¹ᵁ V := fun _ hx => (hTle hx).1.1
  have hTV₂ : T ≤ pullback.snd g g ⁻¹ᵁ V₂ := fun _ hx => (hTle hx).1.2
  have hTV₃ : T ≤ mulMap g LG ⁻¹ᵁ V₃ := fun _ hx => (hTle hx).2
  set t : ↥(↑T : Scheme.{u}) := ⟨z', hzT⟩ with ht
  obtain ⟨ρ₂, -, hρ₂⟩ := exists_ρ g LG d V₂ hV₂ ω hωf
  obtain ⟨ρ₃, -, hρ₃⟩ := exists_ρ g LG d V₃ hV₃ ω hωf
  obtain ⟨η₂, hη₂⟩ := (g.topToSections_bijective_of_isAffineOpen d hU₂).2
    ((g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  obtain ⟨η₃, hη₃⟩ := (g.topToSections_bijective_of_isAffineOpen d hU₃).2
    ((g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  obtain ⟨ηe, hηe⟩ := (g.topToSections_bijective_of_isAffineOpen d hUe).2
    ((g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  have hz₁ : z ∈ (φ₂ g V ⁻¹ᵁ U₂ ⊓ φm g LG V ⁻¹ᵁ U₃ : (XV g V).Opens) := ⟨hbU₂, hcU₃⟩
  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hzW₁, hW₁le⟩ := (XV g V).isBasis_affineOpens.exists_subset_of_mem_open
    hz₁
    (φ₂ g V ⁻¹ᵁ U₂ ⊓ φm g LG V ⁻¹ᵁ U₃).isOpen
  set b : ↥(↑V₂ : Scheme.{u}) := ((pullback.snd g g).resLE V₂ T hTV₂).base t with hb
  have hbι : (Scheme.Opens.ι V₂).base b = (pullback.snd g g).base z' := by
    rw [hb, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]; rfl
  have hσb_e : (φ₂ g V₂).base ((σV g LG V₂).base b) ∈ Ue := by
    rw [← Scheme.Hom.comp_apply, σV_φ₂, show (LG.one (Scheme.Opens.ι V₂ ≫ g)).1 = eV g LG V₂ from
      rfl, eV_eq,
      Scheme.Hom.comp_apply]
    exact hUe₀ _
  have hσb_m : (φm g LG V₂).base ((σV g LG V₂).base b) ∈ U₂ := by
    rw [← Scheme.Hom.comp_apply, σV_φm, hbι]; exact hbU₂
  obtain ⟨_, ⟨W₂, hW₂, rfl⟩, hbW₂, hW₂le⟩ := (XV g V₂).isBasis_affineOpens.exists_subset_of_mem_open
    (show (σV g LG V₂).base b ∈ (φ₂ g V₂ ⁻¹ᵁ Ue ⊓ φm g LG V₂ ⁻¹ᵁ U₂ : (XV g V₂).Opens) from ⟨hσb_e,
      hσb_m⟩)
    (φ₂ g V₂ ⁻¹ᵁ Ue ⊓ φm g LG V₂ ⁻¹ᵁ U₂).isOpen
  set c : ↥(↑V₃ : Scheme.{u}) := ((mulMap g LG).resLE V₃ T hTV₃).base t with hc
  have hcι : (Scheme.Opens.ι V₃).base c = (mulMap g LG).base z' := by
    rw [hc, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]; rfl
  have hσc_e : (φ₂ g V₃).base ((σV g LG V₃).base c) ∈ Ue := by
    rw [← Scheme.Hom.comp_apply, σV_φ₂, show (LG.one (Scheme.Opens.ι V₃ ≫ g)).1 = eV g LG V₃ from
      rfl, eV_eq,
      Scheme.Hom.comp_apply]
    exact hUe₀ _
  have hσc_m : (φm g LG V₃).base ((σV g LG V₃).base c) ∈ U₃ := by
    rw [← Scheme.Hom.comp_apply, σV_φm, hcι]; exact hcU₃
  obtain ⟨_, ⟨W₃, hW₃, rfl⟩, hcW₃, hW₃le⟩ := (XV g V₃).isBasis_affineOpens.exists_subset_of_mem_open
    (show (σV g LG V₃).base c ∈ (φ₂ g V₃ ⁻¹ᵁ Ue ⊓ φm g LG V₃ ⁻¹ᵁ U₃ : (XV g V₃).Opens) from ⟨hσc_e,
      hσc_m⟩)
    (φ₂ g V₃ ⁻¹ᵁ Ue ⊓ φm g LG V₃ ⁻¹ᵁ U₃).isOpen
  set ψ := ψT g LG T T le_rfl with hψ
  have hψ₁ : (κ1 g LG T V hTV).base (ψ.base t) ∈ W₁ := by
    rw [← Scheme.Hom.comp_apply, hψ, ψT_κ1]
    have : ((pullback g g).homOfLE (le_rfl.trans hTV)).base t = z := by
      apply (ιV g V).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply]
      change ((pullback g g).homOfLE _ ≫ (pullback.fst g g ⁻¹ᵁ V).ι).base t = z'
      rw [Scheme.homOfLE_ι]; rfl
    rw [this]; exact hzW₁
  have hψ₂ : (κ2 g T V₂ hTV₂).base (ψ.base t) ∈ W₂ := by
    rw [← Scheme.Hom.comp_apply, hψ, ψT_κ2, Scheme.Hom.comp_apply]; exact hbW₂
  have hψ₃ : (κ3 g LG T V₃ hTV₃).base (ψ.base t) ∈ W₃ := by
    rw [← Scheme.Hom.comp_apply, hψ, ψT_κ3, Scheme.Hom.comp_apply]; exact hcW₃
  obtain ⟨_, ⟨W, hW, rfl⟩, htW, hWle⟩ := (XT g T).isBasis_affineOpens.exists_subset_of_mem_open
    (show ψ.base t ∈ (κ1 g LG T V hTV ⁻¹ᵁ W₁ ⊓ κ2 g T V₂ hTV₂ ⁻¹ᵁ W₂ ⊓ κ3 g LG T V₃ hTV₃ ⁻¹ᵁ W₃ :
      (XT g T).Opens)
      from ⟨⟨hψ₁, hψ₂⟩, hψ₃⟩) (κ1 g LG T V hTV ⁻¹ᵁ W₁ ⊓ κ2 g T V₂ hTV₂ ⁻¹ᵁ W₂ ⊓ κ3 g LG T V₃ hTV₃
        ⁻¹ᵁ W₃).isOpen
  have hWW₁ : W ≤ κ1 g LG T V hTV ⁻¹ᵁ W₁ := fun _ hx => (hWle hx).1.1
  have hWW₂ : W ≤ κ2 g T V₂ hTV₂ ⁻¹ᵁ W₂ := fun _ hx => (hWle hx).1.2
  have hWW₃ : W ≤ κ3 g LG T V₃ hTV₃ ⁻¹ᵁ W₃ := fun _ hx => (hWle hx).2
  have hW₁a : W₁ ≤ φ₂ g V ⁻¹ᵁ U₂ := fun _ hx => (hW₁le hx).1
  have hW₁b : W₁ ≤ φm g LG V ⁻¹ᵁ U₃ := fun _ hx => (hW₁le hx).2
  have hW₂a : W₂ ≤ φ₂ g V₂ ⁻¹ᵁ Ue := fun _ hx => (hW₂le hx).1
  have hW₂b : W₂ ≤ φm g LG V₂ ⁻¹ᵁ U₂ := fun _ hx => (hW₂le hx).2
  have hW₃a : W₃ ≤ φ₂ g V₃ ⁻¹ᵁ Ue := fun _ hx => (hW₃le hx).1
  have hW₃b : W₃ ≤ φm g LG V₃ ⁻¹ᵁ U₃ := fun _ hx => (hW₃le hx).2
  have hWU₂ : W ≤ (ιT g T ≫ (Pby g LG).1) ⁻¹ᵁ U₂ := by
    rw [← κ1_φ₂ g LG T V hTV, Scheme.Hom.comp_preimage]; exact fun _ hx => hW₁a (hWW₁ hx)
  have hWU₃ : W ≤ (ιT g T ≫ (Paby g LG).1) ⁻¹ᵁ U₃ := by
    rw [← κ1_φm g LG T V hTV, Scheme.Hom.comp_preimage]; exact fun _ hx => hW₁b (hWW₁ hx)
  have hWUe : W ≤ φ3 g T ⁻¹ᵁ Ue := by
    rw [← κ2_φ₂ g T V₂ hTV₂, Scheme.Hom.comp_preimage]; exact fun _ hx => hW₂a (hWW₂ hx)
  have coc := cocycle_chart g LG d ω hωf V V₂ V₃ U₂ U₃ Ue hV hV₂ hV₃ hU₂ hU₃ hUe T hT hTV hTV₂ hTV₃
    ρ hρ ρ₂ hρ₂ ρ₃ hρ₃ η₂ hη₂ η₃ hη₃ ηe hηe W₁ hW₁ hW₁a hW₁b W₂ hW₂ hW₂a hW₂b W₃ hW₃ hW₃a hW₃b
    W hW hWW₁ hWW₂ hWW₃ hWU₂ hWU₃ hWUe
  set O' : (↑T : Scheme.{u}).Opens := ψ ⁻¹ᵁ W with hO'
  have htO' : t ∈ O' := htW
  have coc' := congrArg (ψ.appLE W O' le_rfl) coc
  rw [map_mul] at coc'
  have lamT : ∀ (Vi : G.Opens) (r : pullback g g ⟶ G) (hTVi : T ≤ r ⁻¹ᵁ Vi) (hr : r ≫ g = gGG g)
      (ρi : Γ(XV g Vi, ⊤)) (hρi : (σV g LG Vi).appTop ρi = (Scheme.Opens.ι Vi ≫ g).appTop lam)
      (Wi : (XV g Vi).Opens) (f : (↑T : Scheme.{u}) ⟶ XV g Vi) (hf : f = r.resLE Vi T hTVi ≫ σV g LG
        Vi)
      (hO : O' ≤ f ⁻¹ᵁ Wi),
      f.appLE Wi O' hO ((XV g Vi).presheaf.map (homOfLE (le_top : Wi ≤ ⊤)).op ρi) =
        (↑T : Scheme.{u}).presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op ((Scheme.Opens.ι T ≫ gGG
          g).appTop lam) := by
    intro Vi r hTVi hr ρi hρi Wi f hf hO
    rw [SectionMaps.appLE_map_top, hf, SectionMaps.comp_appTop_apply, hρi, ←
      SectionMaps.comp_appTop_apply,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hr]
  have e₃ := lamT V₃ (mulMap g LG) hTV₃ (mulMap_comp g LG) ρ₃ (hB V₃ hV₃ ρ₃ hρ₃) W₃
    (ψ ≫ κ3 g LG T V₃ hTV₃) (by rw [hψ, ψT_κ3]) (by
      rw [Scheme.Hom.comp_preimage]
      exact fun _ hx => hWW₃ hx)
  have e₂ := lamT V₂ (pullback.snd g g) hTV₂ pullback.condition.symm ρ₂ (hB V₂ hV₂ ρ₂ hρ₂) W₂
    (ψ ≫ κ2 g T V₂ hTV₂) (by rw [hψ, ψT_κ2]) (by
      rw [Scheme.Hom.comp_preimage]
      exact fun _ hx => hWW₂ hx)
  rw [SectionMaps.appLE_appLE ψ (κ3 g LG T V₃ hTV₃) W₃ W O' hWW₃ le_rfl
      (by rw [Scheme.Hom.comp_preimage]; exact fun _ hx => hWW₃ hx),
    SectionMaps.appLE_appLE ψ (κ2 g T V₂ hTV₂) W₂ W O' hWW₂ le_rfl
      (by rw [Scheme.Hom.comp_preimage]; exact fun _ hx => hWW₂ hx),
    SectionMaps.appLE_appLE ψ (κ1 g LG T V hTV) W₁ W O' hWW₁ le_rfl
      (by rw [Scheme.Hom.comp_preimage]; exact fun _ hx => hWW₁ hx), e₃, e₂] at coc'
  have hΛ : IsUnit ((↑T : Scheme.{u}).presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op ((Scheme.Opens.ι T
    ≫ gGG g).appTop lam)) :=
    (hlam.map _).map _
  have key : (ψ ≫ κ1 g LG T V hTV).appLE W₁ O' (by
      rw [Scheme.Hom.comp_preimage]
      exact fun _ hx => hWW₁ hx)
      ((XV g V).presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op ρ) = 1 :=
    hΛ.mul_right_cancel (coc'.symm.trans (one_mul _).symm)
  set j : (↑T : Scheme.{u}) ⟶ XV g V := (pullback g g).homOfLE (le_rfl.trans hTV) with hj
  have hjt : j.base t = z := by
    apply (ιV g V).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply]
    change ((pullback g g).homOfLE _ ≫ (pullback.fst g g ⁻¹ᵁ V).ι).base t = z'
    rw [Scheme.homOfLE_ι]; rfl
  have hψκ1 : ψ ≫ κ1 g LG T V hTV = j := by rw [hψ, ψT_κ1]
  rw [SectionMaps.appLE_congr hψκ1 W₁ O' _ (by
      rw [← hψκ1, Scheme.Hom.comp_preimage]
      exact fun _ hx => hWW₁ hx),
    SectionMaps.appLE_map_top] at key
  refine ⟨j ''ᵁ O', ⟨hjt ▸ ⟨t, htO', rfl⟩, ?_⟩⟩
  apply (ConcreteCategory.bijective_of_isIso (j.appIso O').hom).1
  rw [map_one, Scheme.Hom.appIso_hom', SectionMaps.appLE_map_top]
  exact key

omit [Smooth g] in
theorem step7_invariance'_of_B
    (hB : ∃ lam : Γ(Spec (CommRingCat.of K), ⊤), IsUnit lam ∧
      ∀ (V : G.Opens) (hV : IsAffineOpen V) (ρ : Γ(XV g V, ⊤)),
        (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) (ωglob' g LG d)) =
          ρ • (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) (ωglob' g LG d)) →
        (σV g LG V).appTop ρ = (V.ι ≫ g).appTop lam)
    (V : G.Opens) (hV : IsAffineOpen V)
    (ω : Γ(g.topDifferentials d, ⊤)) (hω : ω = ωglob' g LG d) :
    (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) =
      (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω) := by
  subst hω
  obtain ⟨ρ, -, hρ⟩ := exists_ρ g LG d V hV (ωglob' g LG d) (ωglob'_frame g LG d)
  have h1 := ρ_eq_one g LG d hB V hV ρ hρ
  rw [h1, one_smul] at hρ
  exact hρ

end asm

end TranslationForms

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)
variable (V : G.Opens) (hV : IsAffineOpen V)

section smooth
variable [Smooth g] [SmoothOfRelativeDimension d g]

omit [Smooth g] in
theorem step7_invariance' (ω : Γ(g.topDifferentials d, ⊤)) (hω : ω = ωglob' g LG d) :
    (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) =
      (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω) :=
  step7_invariance'_of_B g LG d (ratio_unit_section_const g LG d) V hV ω hω

end smooth

omit hV in
lemma appLE_ιV_comp (ψ : pullback g g ⟶ G) (U : G.Opens) (W : (XV g V).Opens)
    (hW : ιV g V ''ᵁ W ≤ ψ ⁻¹ᵁ U) (hW' : W ≤ (ιV g V ≫ ψ) ⁻¹ᵁ U) :
    (ιV g V ≫ ψ).appLE U W hW' = ψ.appLE U (ιV g V ''ᵁ W) hW := by
  rw [← Scheme.Hom.appLE_comp_appLE (ιV g V) ψ U (ιV g V ''ᵁ W) W hW
    ((ιV g V).preimage_image_eq W).ge, Scheme.Opens.ι_appLE]
  exact Scheme.Hom.appLE_map _ _ _

lemma constToPresheaf_gXV_app (W : (XV g V).Opens) (hW : ιV g V ''ᵁ W ≤ pullback.fst g g ⁻¹ᵁ V) :
    (gXV g V hV).constToPresheaf.app (op W) = (pullback.fst g g).appLE V (ιV g V ''ᵁ W) hW := by
  have hc := Scheme.Hom.appLE_comp_appLE (pullback.fst g g ∣_ V) hV.isoSpec.hom
    ⊤ ⊤ W (show ⊤ ≤ hV.isoSpec.hom ⁻¹ᵁ ⊤ from le_top)
      (show W ≤ (pullback.fst g g ∣_ V) ⁻¹ᵁ ⊤ from le_top)
  refine (congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of Γ(G, V))).inv ≫ a)
    hc.symm).trans ?_
  have ha : hV.isoSpec.hom.appLE ⊤ ⊤
      (show ⊤ ≤ hV.isoSpec.hom ⁻¹ᵁ ⊤ from le_top) = hV.isoSpec.hom.appTop :=
    Scheme.Hom.appLE_eq_app _
  refine (congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of Γ(G, V))).inv ≫ a ≫
    (pullback.fst g g ∣_ V).appLE ⊤ W
      (show W ≤ (pullback.fst g g ∣_ V) ⁻¹ᵁ ⊤ from le_top)) ha).trans ?_
  rw [IsAffineOpen.isoSpec_hom_appTop, ← Category.assoc, ← Category.assoc,
    show (Scheme.ΓSpecIso (CommRingCat.of ↑Γ(G, V))).inv ≫
        (Scheme.ΓSpecIso Γ(G, V)).hom = 𝟙 _ from (Scheme.ΓSpecIso Γ(G, V)).inv_hom_id,
    Category.id_comp, morphismRestrict_appLE, Scheme.Opens.topIso_inv]
  exact Scheme.Hom.map_appLE' _ _ V.ι_image_top

theorem step8_aux [Smooth g] [SmoothOfRelativeDimension d g]
    (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
    (W : (XV g V).Opens) (hW : IsAffineOpen W) (hWU' : W ≤ φ₂ g V ⁻¹ᵁ U') (hWU'' : W ≤ φm g LG V ⁻¹ᵁ
      U'')
    (iK : Algebra K Γ(XV g V, W)) (i₁ : Algebra Γ(G, V) Γ(XV g V, W))
    (i₂ : Algebra Γ(G, U') Γ(XV g V, W)) (i₃ : Algebra Γ(G, U'') Γ(XV g V, W))
    (h₁ : i₁ = (gXV g V hV).sectionsAlgebra W)
    (h₂ : i₂ = ((φ₂ g V).appLE U' W hWU').hom.toAlgebra)
    (h₃ : i₃ = ((φm g LG V).appLE U'' W hWU'').hom.toAlgebra)
    (ω : Γ(g.topDifferentials d, ⊤))
    (inv : (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) =
      (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω)) :
    let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
    let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
    let _ : Algebra K Γ(XV g V, W) := iK
    let _ : Algebra Γ(G, V) Γ(XV g V, W) := i₁
    let _ : Algebra Γ(G, U') Γ(XV g V, W) := i₂
    let _ : Algebra Γ(G, U'') Γ(XV g V, W) := i₃
    ∀ [_towerV : IsScalarTower K Γ(G, V) Γ(XV g V, W)]
      [_towerU' : IsScalarTower K Γ(G, U') Γ(XV g V, W)]
      [_towerU'' : IsScalarTower K Γ(G, U'') Γ(XV g V, W)],
    ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
      (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
      g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
      g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
      TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(XV g V, W) d ω'' =
        TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(XV g V, W) d ω' := by
  subst h₁ h₂ h₃
  intro algV algU' algU'' algKW algVW algU'W algU''W _ _ _ ω' ω'' hω' hω''
  have e₂ := ChartFormulas.chart_formula_top g (gXV g V hV) (φ₂ g V) d
    (θ₂ g d V hV) (θ₂_formula g d V hV) ω U' hU' W hW hWU' ω' hω'
  have em := ChartFormulas.chart_formula_top g (gXV g V hV) (φm g LG V) d
    (θm g LG d V hV) (θm_formula g LG d V hV) ω U'' hU'' W hW hWU'' ω'' hω''
  apply ((gXV g V hV).topToSections_bijective_of_isAffineOpen d hW).1
  exact em.symm.trans ((congrArg
    (fun s => ((gXV g V hV).topDifferentials d).presheaf.map
      (homOfLE (le_top : W ≤ ⊤)).op s) inv).trans e₂)

theorem keyLeft [Smooth g] [SmoothOfRelativeDimension d g] :
    ∃ ω : Γ(g.topDifferentials d, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∀ (V U' U'' : G.Opens) (_hV : IsAffineOpen V) (_hU' : IsAffineOpen U')
        (_hU'' : IsAffineOpen U'')
        (W : (pullback g g).Opens) (_hW : IsAffineOpen W)
        (hWV : W ≤ pullback.fst g g ⁻¹ᵁ V) (hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U')
        (hWU'' : W ≤ (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1 ⁻¹ᵁ U''),
        let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        let _ : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
        let : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
        let : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
          hWU').hom.toAlgebra
        let : Algebra Γ(G, U'') Γ(pullback g g, W) :=
          ((LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1.appLE U'' W hWU'').hom.toAlgebra
        ∀ [IsScalarTower K Γ(G, V) Γ(pullback g g, W)] [IsScalarTower K Γ(G, U') Γ(pullback g g, W)]
          [IsScalarTower K Γ(G, U'') Γ(pullback g g, W)],
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'' =
            TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω' := by
  refine ⟨ωglob' g LG d, ωglob'_frame g LG d, ?_⟩
  intro V U' U'' hV hU' hU'' W hW hWV hWU' hWU''
  have inv := step7_invariance' g LG d V hV (ωglob' g LG d) rfl
  have hex : ∃ W' : (XV g V).Opens, ιV g V ''ᵁ W' = W :=
    ⟨ιV g V ⁻¹ᵁ W, by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr hWV⟩
  obtain ⟨W', rfl⟩ := hex
  have hW' : IsAffineOpen W' := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion _).mp hW
  have hW'U' : W' ≤ φ₂ g V ⁻¹ᵁ U' := fun x hx => hWU' ⟨x, hx, rfl⟩
  have hW'U'' : W' ≤ φm g LG V ⁻¹ᵁ U'' := fun x hx => hWU'' ⟨x, hx, rfl⟩
  intro algKV algKU' algKU'' aK aV aU' aU'' instV instU' instU'' ω' ω'' hω' hω''
  exact step8_aux (_towerV := instV) (_towerU' := instU') (_towerU'' := instU'')
    g LG d V hV U' U'' hU' hU'' W' hW' hW'U' hW'U'' aK aV aU' aU''
    (congrArg (fun φ : Γ(G, V) ⟶ Γ(XV g V, W') => φ.hom.toAlgebra) (constToPresheaf_gXV_app g V hV
      W' hWV)).symm
    (congrArg (fun φ : Γ(G, U') ⟶ Γ(XV g V, W') => φ.hom.toAlgebra)
      (appLE_ιV_comp g V (pullback.snd g g) U' W' hWU' hW'U')).symm
    (congrArg (fun φ : Γ(G, U'') ⟶ Γ(XV g V, W') => φ.hom.toAlgebra)
      (appLE_ιV_comp g V (mulMap g LG) U'' W' hWU'' hW'U'')).symm
    (ωglob' g LG d) inv ω' ω'' hω' hω''

end TranslationForms

end

end AbelianVarieties.NOSProofs.InvariantTopForms

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.InvariantTopForms
universe u

theorem exists_isFrameOn_topDifferentials_forall_topFormMap_appLE_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g] :
    ∃ ω : Γ(g.topDifferentials d, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∀ (V U' U'' : G.Opens) (_hV : IsAffineOpen V) (_hU' : IsAffineOpen U')
        (_hU'' : IsAffineOpen U'')
        (W : (pullback g g).Opens) (_hW : IsAffineOpen W)
        (hWV : W ≤ pullback.fst g g ⁻¹ᵁ V) (hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U')
        (hWU'' : W ≤ (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1 ⁻¹ᵁ U''),
        let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        let _ : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
        let : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
        let : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
          hWU').hom.toAlgebra
        let : Algebra Γ(G, U'') Γ(pullback g g, W) :=
          ((LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).1.appLE U'' W hWU'').hom.toAlgebra
        ∀ [IsScalarTower K Γ(G, V) Γ(pullback g g, W)] [IsScalarTower K Γ(G, U') Γ(pullback g g, W)]
          [IsScalarTower K Γ(G, U'') Γ(pullback g g, W)],
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'' =
            TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω' :=
  TranslationForms.keyLeft g LG d

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronPort184
