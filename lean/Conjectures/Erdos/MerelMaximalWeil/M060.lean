import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Tactic.Set
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M029
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M044
import Conjectures.Erdos.MerelMaximalWeil.M054

section Src_DotTwoChevalleyPort011

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open AlgebraicCurve

universe u

open AbelianVarieties.NOSProofs.VarietyNormalization.AlgebraicGeometry.NormalizationOfVariety
  (chart_finiteType)

section

namespace AlgebraicGeometry

theorem
    exists_base_eq_isIso_stalkMap_of_isProper_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {P' P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    [IsIntegral P] [IsIntegral P'] (π : P' ⟶ P) [IsProper π]
    (W : P.Opens) (hW : (W : Set P).Nonempty) [IsIso (π ∣_ W)]
    (w : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hwn : IsIntegrallyClosed (P.presheaf.stalk w)) :
    ∃ w' : P', π.base w' = w ∧ IsIso (π.stalkMap w') := by
  classical
  have hLN : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have hDom : IsDomain (P.presheaf.stalk w) := inferInstance
  have hFR : IsFractionRing (P.presheaf.stalk w) P.functionField := inferInstance
  have hK1 : Ring.KrullDimLE 1 (P.presheaf.stalk w) :=
    Ring.krullDimLE_iff.mpr (by rw [hw₁]; exact le_rfl)
  have h4 : IsIntegrallyClosed (P.presheaf.stalk w) ∧ ∀ Q : Ideal (P.presheaf.stalk w), Q ≠ ⊥ →
      Q.IsPrime → Q = IsLocalRing.maximalIdeal (P.presheaf.stalk w) :=
    ⟨hwn, fun Q hQ hQ' => IsLocalRing.eq_maximalIdeal
      ((Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hK1) Q hQ hQ')⟩
  have hVal : ValuationRing (P.presheaf.stalk w) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (P.presheaf.stalk w)).out 4 2).mp h4
  obtain ⟨x, hx⟩ := hW
  have hVne : Nonempty (π ⁻¹ᵁ W) := ⟨(inv (π ∣_ W)).base ⟨x, hx⟩⟩
  let η : ↥(π ⁻¹ᵁ W) := genericPoint (π ⁻¹ᵁ W)
  have hη : (π ⁻¹ᵁ W).ι.base η = genericPoint P' := genericPoint_eq_of_isOpenImmersion _
  have hg : (π ⁻¹ᵁ W).ι ≫ π = (π ∣_ W) ≫ W.ι := (morphismRestrict_ι π W).symm
  have hgen : π.base (genericPoint P') = genericPoint P := by
    rw [← hη, ← Scheme.Hom.comp_apply, hg]
    exact genericPoint_eq_of_isOpenImmersion _
  have hiso₁ : IsIso (((π ⁻¹ᵁ W).ι ≫ π).stalkMap η) := by
    rw [hg]; infer_instance
  have hiso₂ : IsIso (π.stalkMap ((π ⁻¹ᵁ W).ι.base η)) := by
    rw [Scheme.Hom.stalkMap_comp] at hiso₁
    have : π.stalkMap ((π ⁻¹ᵁ W).ι.base η) =
        (π.stalkMap ((π ⁻¹ᵁ W).ι.base η) ≫ (π ⁻¹ᵁ W).ι.stalkMap η) ≫
          inv ((π ⁻¹ᵁ W).ι.stalkMap η) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    exact IsIso.comp_isIso' hiso₁ inferInstance
  have hiso : IsIso (π.stalkMap (genericPoint P')) := by rwa [hη] at hiso₂
  set e' : P'.presheaf.stalk (genericPoint P') ⟶ P.functionField :=
    inv (π.stalkMap (genericPoint P')) ≫ (P.presheaf.stalkCongr (.of_eq hgen)).hom with he'def
  have he' : IsIso e' := by rw [he'def]; infer_instance
  set i₁ : Spec P.functionField ⟶ P' := Spec.map e' ≫ P'.fromSpecStalk (genericPoint P') with hi₁def
  have hcomp : π.stalkMap (genericPoint P') ≫ e' = (P.presheaf.stalkCongr (.of_eq hgen)).hom := by
    rw [he'def, IsIso.hom_inv_id_assoc]
  have hL : i₁ ≫ π = P.fromSpecStalk (genericPoint P) := by
    rw [hi₁def, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, hcomp,
      TopCat.Presheaf.stalkCongr_hom]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (X := P) (x := genericPoint P) (y := π.base (genericPoint P'))
      (Inseparable.of_eq hgen).symm.specializes
  have hRt : Spec.map (CommRingCat.ofHom (algebraMap (P.presheaf.stalk w) P.functionField)) ≫
      P.fromSpecStalk w =
      P.fromSpecStalk (genericPoint P) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes w)
  have hsq : CommSq i₁
      (Spec.map (CommRingCat.ofHom (algebraMap (P.presheaf.stalk w) P.functionField)))
      π (P.fromSpecStalk w) :=
    ⟨hL.trans hRt.symm⟩
  have hUC : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hUC
  obtain ⟨hEx, -⟩ := hUC
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ :=
    (hEx { R := (P.presheaf.stalk w : Type u), commRing := inferInstance, domain := hDom,
            valuationRing := hVal, K := (P.functionField : Type u), field := inferInstance,
            algebra := inferInstance, isFractionRing := hFR,
            i₁ := i₁, i₂ := P.fromSpecStalk w, commSq := hsq }).exists_lift
  change Spec.map (CommRingCat.ofHom (algebraMap (P.presheaf.stalk w) P.functionField)) ≫
    l = i₁ at hl₁
  change l ≫ π = P.fromSpecStalk w at hl₂
  let xw : Spec (P.presheaf.stalk w) := IsLocalRing.closedPoint (P.presheaf.stalk w)
  refine ⟨l.base (xw), ?_, ?_⟩
  · have h := Scheme.Hom.comp_apply l π (xw)
    rw [hl₂] at h
    rw [← h]
    exact Scheme.fromSpecStalk_closedPoint
  · have hθ' : ∀ g : Spec (P.presheaf.stalk w) ⟶ P, g = P.fromSpecStalk w →
        IsIso (Scheme.stalkClosedPointTo g) := by
      rintro g rfl
      rw [Scheme.stalkClosedPointTo_fromSpecStalk]
      infer_instance
    have hθ := hθ' (l ≫ π) hl₂
    rw [Scheme.stalkClosedPointTo_comp] at hθ
    set φ := Scheme.stalkClosedPointTo l with hφ
    have hθ₂ : IsIso (π.stalkMap (l.base (xw)) ≫ φ) := hθ
    have hlF : Spec.map φ ≫ P'.fromSpecStalk _ = l := by
      rw [hφ]; exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
    have hξw : genericPoint P' ⤳ l.base (xw) :=
      genericPoint_specializes _
    have key : φ ≫ CommRingCat.ofHom (algebraMap (P.presheaf.stalk w) P.functionField) =
        P'.presheaf.stalkSpecializes hξw ≫ e' := by
      apply Spec.map_injective
      rw [← cancel_mono (P'.fromSpecStalk (l.base (xw)))]
      rw [Spec.map_comp_assoc, hlF, hl₁, Spec.map_comp_assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hi₁def]
    have hinj : Function.Injective φ.hom := by
      have h2 : Function.Injective
          (φ ≫ CommRingCat.ofHom (algebraMap (P.presheaf.stalk w) P.functionField)).hom := by
        rw [key, CommRingCat.hom_comp, RingHom.coe_comp]
        exact (asIso e').commRingCatIsoToRingEquiv.injective.comp
          (IsFractionRing.injective (P'.presheaf.stalk _) P'.functionField)
      rw [CommRingCat.hom_comp, RingHom.coe_comp] at h2
      exact h2.of_comp
    have hsurj : Function.Surjective φ.hom := by
      have hb' : Function.Surjective
          (π.stalkMap (l.base (xw)) ≫ φ).hom :=
        (@asIso _ _ _ _ _ hθ₂).commRingCatIsoToRingEquiv.surjective
      rw [CommRingCat.hom_comp, RingHom.coe_comp] at hb'
      exact hb'.of_comp
    have hφiso : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hinj, hsurj⟩
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (π.stalkMap _) φ hφiso hθ₂

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace ValuativeProperness

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace

namespace NormalCompactification

theorem isIso_stalkMap_of_isIso_morphismRestrict {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    [IsIso (g ∣_ U)] (x : X) (hx : g.base x ∈ U) : IsIso (g.stalkMap x) := by
  have : IsOpenImmersion ((g ⁻¹ᵁ U).ι ≫ g) := by
    rw [← morphismRestrict_ι]; infer_instance
  obtain ⟨x', rfl⟩ : ∃ x' : ↥((g ⁻¹ᵁ U : X.Opens) : Scheme.{u}), (g ⁻¹ᵁ U).ι x' = x :=
    ⟨⟨x, hx⟩, rfl⟩
  have h := Scheme.Hom.stalkMap_comp (g ⁻¹ᵁ U).ι g x'
  have i1 : IsIso (((g ⁻¹ᵁ U).ι ≫ g).stalkMap x') := inferInstance
  have i2 : IsIso ((g ⁻¹ᵁ U).ι.stalkMap x') := inferInstance
  rw [h] at i1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i2 i1

end NormalCompactification

end ValuativeProperness
end SchemeTheory

namespace AlgebraicGeometry

open SchemeTheory.ValuativeProperness.NormalCompactification

theorem
    exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (D : P.Opens)
      (τ : (D : Scheme.{u}) ⟶ X) (V : X.Opens) (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u})),
      IsProper p ∧ IsIntegral P ∧ (∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) ∧
      IsProper τ ∧ τ ≫ f = D.ι ≫ p ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧ ι ≫ τ = V.ι := by
  obtain ⟨X', Pt, π, j, q, hπ, -, hj, hq, hjq, hX', hPt, U, hU, hiso⟩ :=
    exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral f
  have : IsProper π := hπ
  have : IsOpenImmersion j := hj
  have : IsProper q := hq
  have : IsIntegral X' := hX'
  have : IsIntegral Pt := hPt
  have : IsIso (π ∣_ U) := hiso
  obtain ⟨P, ν, hPint, hPn, hνfin, -, -, hνiso⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k q
  have : IsIntegral P := hPint
  have : IsFinite ν := hνfin
  let U₀ : Pt.Opens := j.opensRange
  let D : P.Opens := ν ⁻¹ᵁ U₀
  let τ : (D : Scheme.{u}) ⟶ X := (ν ∣_ U₀) ≫ j.isoOpensRange.inv ≫ π
  let U₁ : Pt.Opens := j ''ᵁ (π ⁻¹ᵁ U)
  have hU₁ : ∀ z ∈ U₁, IsIntegrallyClosed (Pt.presheaf.stalk z) := by
    rintro _ ⟨y, hy, rfl⟩
    have : IsIso (π.stalkMap y) := isIso_stalkMap_of_isIso_morphismRestrict π U y hy
    have : IsIntegrallyClosed (X'.presheaf.stalk y) := by
      have : IsIntegrallyClosed (X.presheaf.stalk (π.base y)) := hX (π.base y)
      exact IsIntegrallyClosed.of_equiv (asIso (π.stalkMap y)).commRingCatIsoToRingEquiv
    exact IsIntegrallyClosed.of_equiv (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
  have hνU₁ : IsIso (ν ∣_ U₁) := hνiso U₁ hU₁
  have hle : ν ⁻¹ᵁ U₁ ≤ D := by
    intro z hz
    change ν.base z ∈ U₀
    obtain ⟨y, -, hy⟩ := hz
    exact ⟨y, hy⟩
  let ι : (U : Scheme.{u}) ⟶ (D : Scheme.{u}) :=
    inv (π ∣_ U) ≫ (j.isoImage (π ⁻¹ᵁ U)).hom ≫ inv (ν ∣_ U₁) ≫ P.homOfLE hle
  refine ⟨P, ν ≫ q, D, τ, U, ι, inferInstance, hPint, hPn, inferInstance, ?_, ?_, inferInstance, ?_⟩
  · simp only [τ, Category.assoc]
    rw [← hjq, j.isoOpensRange_inv_comp_assoc, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  · have : (U : Set X).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      exact hU (TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_bot.symm))
    obtain ⟨x, hx⟩ := this
    exact ⟨⟨x, hx⟩⟩
  · rw [← cancel_epi (π ∣_ U)]
    have hm : (j.isoImage (π ⁻¹ᵁ U)).hom ≫ inv (ν ∣_ U₁) ≫ P.homOfLE hle ≫ (ν ∣_ U₀) =
        (π ⁻¹ᵁ U).ι ≫ j.isoOpensRange.hom := by
      rw [← cancel_mono U₀.ι]
      simp only [Category.assoc, morphismRestrict_ι]
      rw [Scheme.homOfLE_ι_assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
        Scheme.Hom.isoImage_hom_ι]
      simp only [U₀, Scheme.Hom.isoOpensRange_hom_ι]
    simp only [ι, τ, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc (j.isoImage _).hom, ← Category.assoc ((j.isoImage _).hom ≫ _),
      ← Category.assoc (((j.isoImage _).hom ≫ _) ≫ _)]
    simp only [Category.assoc] at hm ⊢
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hm; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [hra1, Iso.hom_inv_id_assoc, morphismRestrict_ι]

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace ValuativeProperness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace StalkValuations

variable {k : Type u} [Field k]

noncomputable def stalkValuationSubring (V : Scheme.{u}) [IsIntegral V] (z : V)
    [ValuationRing (V.presheaf.stalk z)] :
    ValuationSubring V.functionField where
  toSubring := (algebraMap (V.presheaf.stalk z) V.functionField).range
  mem_or_inv_mem' x := by
    rcases ValuationRing.isInteger_or_isInteger (V.presheaf.stalk z) x with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem valuationRing_of_ringKrullDim_eq_one {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (h1 : ringKrullDim R = 1) (hn : IsIntegrallyClosed R) :
    ValuationRing R := by
  have hnf : ¬ IsField R := by
    intro hF
    have := ringKrullDim_eq_zero_of_isField hF
    rw [h1] at this; exact one_ne_zero this
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [h1]; exact le_rfl)
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
  have h4 : IsIntegrallyClosed R ∧ ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨hn, IsLocalRing.maximalIdeal R, ⟨hm, inferInstance⟩,
      fun P hP => IsLocalRing.eq_maximalIdeal (hP.2.isMaximal_of_ne_bot hP.1)⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 4 2).mp h4

end StalkValuations

namespace Transcendence

variable {k : Type u} [Field k]

theorem c_eq_algebraMap_germ {Y : Scheme.{u}} [IsIntegral Y]
    (fY : Y ⟶ Spec (.of k)) (y : Y) (x : k) :
    baseToFunctionField fY x = algebraMap (Y.presheaf.stalk y) Y.functionField
      ((Y.presheaf.germ ⊤ y trivial).hom
        (fY.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x))) := by
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
  exact (Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial
    (fY.appTop ((Scheme.ΓSpecIso (.of k)).inv x))).symm

end Transcendence

namespace Transcendence

variable {k : Type u} [Field k]

theorem isScalarTower_chart_ff {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.Opens) [Nonempty U] :
    let : Algebra k Γ(X, U) := f.sectionsAlgebra U
    let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    IsScalarTower k Γ(X, U) X.functionField := by
  intro algA algK
  refine IsScalarTower.of_algebraMap_eq' ?_
  change (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) =
    (X.germToFunctionField U).hom.comp
      ((f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  have hgerm : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.germToFunctionField U =
      X.presheaf.germ ⊤ (genericPoint X) trivial :=
    X.presheaf.germ_res _ _ _
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, ← RingHom.comp_assoc]
  congr 1
  rw [← hgerm]
  rfl

theorem trdeg_eq_of_isFractionRing (k A K : Type u) [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    Algebra.trdeg k K = Algebra.trdeg k A := by
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr (IsFractionRing.injective A K)
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have h := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h
  exact h.symm

theorem exists_nat_trdeg_functionField {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    ∃ n : ℕ, Algebra.trdeg k X.functionField = n ∧ topologicalKrullDim X = (n : WithBot ℕ∞) := by
  intro algK
  obtain ⟨_, ⟨U, hU, rfl⟩, hζU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hζU⟩⟩
  let algA : Algebra k Γ(X, U) := f.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(X, U) := chart_finiteType f hU
  have : IsScalarTower k Γ(X, U) X.functionField := isScalarTower_chart_ff f U
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have htr : Algebra.trdeg k X.functionField = Algebra.trdeg k Γ(X, U) :=
    trdeg_eq_of_isFractionRing k Γ(X, U) X.functionField
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := k) (S := Γ(X, U)))
  refine ⟨n, htr.trans hn, ?_⟩
  rw [topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral f hU ⟨_, hζU⟩,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k Γ(X, U), hn, Cardinal.toENat_nat]
  rfl

theorem trdeg_residueField_stalk_eq {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (z : X) (hz : ringKrullDim (X.presheaf.stalk z) = 1)
    (n : ℕ) (hX : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    let : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk z)) :=
      ((IsLocalRing.residue _).comp ((X.presheaf.germ ⊤ z trivial).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra
    Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z)) = (n - 1 : ℕ) := by
  intro alg
  have hL1 :
      (Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) :
        WithBot ℕ∞) =
      topologicalKrullDim ↥(closure ({z} : Set X)) :=
    AlgebraicGeometry.toENat_trdeg_residueField_eq_topologicalKrullDim_closure f z
  have hcd := ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral f z
  rw [hz, hX, ← hL1] at hcd
  have h1 : (1 : WithBot ℕ∞) +
      Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) =
      ((n : ℕ∞) : WithBot ℕ∞) := hcd
  have h2 : (1 : ℕ∞) +
      Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) = n := by
    exact_mod_cast h1
  have h3 : Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) =
      (n - 1 : ℕ) := by
    have hfin :
        Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) ≠ ⊤ := by
      intro ht
      rw [ht, add_top] at h2
      exact ENat.top_ne_natCast n h2
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at h2 ⊢
    have : 1 + m = n := by exact_mod_cast h2
    congr 1
    omega
  exact Cardinal.toENat_eq_natCast.mp h3

end Transcendence

namespace StalkValuations

theorem core {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (α : V ⟶ Y) (hdom : DenseRange α.base)
    (z : V) [ValuationRing (V.presheaf.stalk z)]
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base z)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ =
        Y.fromSpecStalk (genericPoint Y))
      (φ : CommRingCat.of O ⟶ V.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = V.fromSpecStalk z ≫ α ∧
      O = (stalkValuationSubring V z).comap (α.functionFieldMap hdom) := by
  classical
  set y := α.base z with hy
  let K := Y.functionField
  let L := V.functionField
  let R := V.presheaf.stalk z
  let S := Y.presheaf.stalk y
  let ψ : K →+* L := α.functionFieldMap hdom
  let A : ValuationSubring L := stalkValuationSubring V z
  let O : ValuationSubring K := A.comap ψ
  have hSO : ∀ s : S, algebraMap S K s ∈ O := fun s => by
    rw [ValuationSubring.mem_comap]
    rw [show ψ (algebraMap S K s) = algebraMap R L ((α.stalkMap z).hom s) from
      α.functionFieldMap_algebraMap_stalk hdom z s]
    exact ⟨_, rfl⟩
  let σ : S →+* O := (algebraMap S K).codRestrict O.toSubring hSO
  have hinjRL : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  let eA : R ≃+* A := RingEquiv.ofBijective (algebraMap R L).rangeRestrict
    ⟨fun a b h => hinjRL (congrArg Subtype.val h), (algebraMap R L).rangeRestrict_surjective⟩
  let ρ : O →+* A :=
    ψ.restrict O.toSubring A.toSubring (fun a ha => ValuationSubring.mem_comap.mp ha)
  let φ : O →+* R := eA.symm.toRingHom.comp ρ
  have hφval : ∀ a : O, algebraMap R L (φ a) = ψ (a : K) := fun a => by
    change ((eA (eA.symm (ρ a))) : L) = ψ a
    rw [RingEquiv.apply_symm_apply]; rfl
  have hφσ : ∀ s : S, φ (σ s) = (α.stalkMap z).hom s := fun s =>
    hinjRL (by rw [hφval]; exact α.functionFieldMap_algebraMap_stalk hdom z s)
  have hφloc : IsLocalHom φ := by
    constructor
    intro a ha
    have hAunit : IsUnit (ρ a) := by
      have h := ha.map eA.toRingHom
      change IsUnit (eA (eA.symm (ρ a))) at h
      rwa [eA.apply_symm_apply] at h
    have ha0 : (a : K) ≠ 0 := by
      rintro h0
      apply hAunit.ne_zero
      ext; change ψ a = 0; rw [h0, map_zero]
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hAunit
    have hbv : (b : L) = (ψ a)⁻¹ := by
      have : ψ a * (b : L) = 1 := congrArg Subtype.val hb
      exact (eq_inv_of_mul_eq_one_right this)
    have hinvA : (ψ a)⁻¹ ∈ A := hbv ▸ b.2
    have hinvO : (a : K)⁻¹ ∈ O := by
      rw [ValuationSubring.mem_comap, map_inv₀]; exact hinvA
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinvO⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  have hO : O ≠ ⊤ := by
    have hSnf : ¬ IsField S := fun hF => hnd (ringKrullDim_eq_zero_of_isField hF)
    have hmS : IsLocalRing.maximalIdeal S ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hSnf
    obtain ⟨s, hsm, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmS
    have hsu : ¬ IsUnit (σ s) := by
      intro hu
      have h1 : IsUnit (φ (σ s)) := hu.map φ
      rw [hφσ] at h1
      have h2 : IsUnit s := (isUnit_map_iff (α.stalkMap z).hom s).mp h1
      exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal s).mp hsm)) h2
    have hs0' : ((σ s : O) : K) ≠ 0 := by
      change algebraMap S K s ≠ 0
      exact fun h => hs0 (IsFractionRing.injective S K (by rw [h, map_zero]))
    intro htop
    apply hsu
    have hinv : ((σ s : O) : K)⁻¹ ∈ O := by
      have : ∀ x : K, x ∈ O := fun x => by rw [htop]; trivial
      exact this _
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hs0')⟩
  let ℓ₀ : Spec (CommRingCat.of O) ⟶ Y := Spec.map (CommRingCat.ofHom σ) ≫ Y.fromSpecStalk y
  have hℓ₀ : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ ℓ₀ =
      Y.fromSpecStalk (genericPoint Y) := by
    simp only [ℓ₀, ← Spec.map_comp_assoc]
    have : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap O K) =
        Y.presheaf.stalkSpecializes (genericPoint_specializes y) := by
      ext s; rfl
    rw [this, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ ℓ₀ = V.fromSpecStalk z ≫ α := by
    simp only [ℓ₀, ← Spec.map_comp_assoc]
    have : CommRingCat.ofHom σ ≫ CommRingCat.ofHom φ = α.stalkMap z := by
      ext s; exact hφσ s
    rw [this, Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨O, hO, ℓ₀, hℓ₀, CommRingCat.ofHom φ, hφloc, hφ, rfl⟩

end StalkValuations

end ValuativeProperness
end SchemeTheory

namespace AlgebraicGeometry

open SchemeTheory.ValuativeProperness.Transcendence
open SchemeTheory.ValuativeProperness.StalkValuations

theorem
    exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ =
        Y.fromSpecStalk (genericPoint Y))
      (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O)
      (_ : ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0)
      (φ : CommRingCat.of O ⟶ X.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α := by
  classical
  let uz : (U : Scheme.{u}) := ⟨z, hzU⟩
  have : Nonempty ↥(U : Scheme.{u}) := ⟨⟨z, hzU⟩⟩
  have : IsIntegral (U : Scheme.{u}) := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  have hiso : IsIso (U.ι.stalkMap uz) := inferInstance
  let e : X.presheaf.stalk z ≅ (U : Scheme.{u}).presheaf.stalk uz :=
    @asIso _ _ _ _ (U.ι.stalkMap uz) hiso
  have : IsLocallyNoetherian (U : Scheme.{u}) := inferInstance
  have : IsNoetherianRing ((U : Scheme.{u}).presheaf.stalk uz) := inferInstance
  have : ValuationRing ((U : Scheme.{u}).presheaf.stalk uz) := by
    apply valuationRing_of_ringKrullDim_eq_one
    · rw [← hz₁]; exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm
    · have : IsIntegrallyClosed (X.presheaf.stalk z) := hzn
      exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv
  have hnd' : ringKrullDim (Y.presheaf.stalk (α.base uz)) ≠ 0 := hnd
  obtain ⟨O, hO, ℓ₀, hℓ₀, φ, hφloc, hφ, hOeq⟩ := core α hdom uz hnd'
  obtain ⟨d, hd, g, hg, hind⟩ : ∃ (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O),
      ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0 := by
    let cK : k →+* Y.functionField := baseToFunctionField fY
    let cL : k →+* (U : Scheme.{u}).functionField := baseToFunctionField (U.ι ≫ fX)
    let algK : Algebra k Y.functionField := cK.toAlgebra
    let algL : Algebra k (U : Scheme.{u}).functionField := cL.toAlgebra
    let algKL : Algebra Y.functionField (U : Scheme.{u}).functionField :=
      α.functionFieldAlgebraOfDenseRange hdom
    have hscalar (x : k) : α.functionFieldMap hdom (cK x) = cL x :=
      (Scheme.Hom.functionFieldMap_baseToFunctionField fY α hdom x).trans
        (congrArg (fun q : (U : Scheme.{u}) ⟶ Spec (.of k) => baseToFunctionField q x) hα)
    have : IsScalarTower k Y.functionField (U : Scheme.{u}).functionField :=
      IsScalarTower.of_algebraMap_eq (fun x => (hscalar x).symm)
    obtain ⟨nY, hnY, hdimY⟩ := exists_nat_trdeg_functionField (k := k) fY
    obtain ⟨nV, hnV, hdimV⟩ := exists_nat_trdeg_functionField (k := k) (U.ι ≫ fX)
    let A : ValuationSubring (U : Scheme.{u}).functionField :=
      stalkValuationSubring (U : Scheme.{u}) uz
    have hkA : ∀ x : k, algebraMap k (U : Scheme.{u}).functionField x ∈ A := fun x => by
      change cL x ∈ A
      rw [show cL x = _ from c_eq_algebraMap_germ (U.ι ≫ fX) uz x]
      exact ⟨_, rfl⟩
    have hz1' : ringKrullDim ((U : Scheme.{u}).presheaf.stalk uz) = 1 := by
      rw [← hz₁]; exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm
    have hA : let : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp
          ((algebraMap k (U : Scheme.{u}).functionField).codRestrict A.toSubring hkA)).toAlgebra
        ((nV - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A) := by
      intro algA'
      let R := (U : Scheme.{u}).presheaf.stalk uz
      have hinjRL : Function.Injective (algebraMap R (U : Scheme.{u}).functionField) :=
        IsFractionRing.injective R _
      let eA : R ≃+* A :=
        RingEquiv.ofBijective (algebraMap R (U : Scheme.{u}).functionField).rangeRestrict
          ⟨fun a b h => hinjRL (congrArg Subtype.val h),
            (algebraMap R (U : Scheme.{u}).functionField).rangeRestrict_surjective⟩
      let gR : k →+* R := (((U : Scheme.{u}).presheaf.germ ⊤ uz trivial).hom.comp
        ((U.ι ≫ fX).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
      let algR : Algebra k (IsLocalRing.ResidueField R) :=
        ((IsLocalRing.residue R).comp gR).toAlgebra
      have hA2 : Algebra.trdeg k (IsLocalRing.ResidueField R) = (nV - 1 : ℕ) :=
        trdeg_residueField_stalk_eq (k := k) (U.ι ≫ fX) uz hz1' nV hdimV
      let eκ : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField A :=
        IsLocalRing.ResidueField.mapEquiv eA
      have hcomm : ∀ x : k, eκ (algebraMap k (IsLocalRing.ResidueField R) x) =
          algebraMap k (IsLocalRing.ResidueField A) x := by
        intro x
        change IsLocalRing.ResidueField.mapEquiv eA (IsLocalRing.residue R (gR x)) =
          IsLocalRing.residue A
            ((algebraMap k (U : Scheme.{u}).functionField).codRestrict A.toSubring hkA x)
        have h1 : IsLocalRing.ResidueField.mapEquiv eA (IsLocalRing.residue R (gR x)) =
            IsLocalRing.residue A (eA (gR x)) := rfl
        rw [h1]
        congr 1
        apply Subtype.ext
        change algebraMap R (U : Scheme.{u}).functionField (gR x) = cL x
        exact (c_eq_algebraMap_germ (U.ι ≫ fX) uz x).symm
      let eκa : IsLocalRing.ResidueField R ≃ₐ[k] IsLocalRing.ResidueField A :=
        AlgEquiv.ofRingEquiv (f := eκ) hcomm
      rw [← eκa.trdeg_eq, hA2]
    have hTR :=
      ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField A hkA nY nV hnY hnV hA
    have hnY1 : 1 ≤ nY := by
      by_contra hlt
      have h0 : nY = 0 := by omega
      have hcd := ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral fY
        (α.base uz)
      rw [hdimY, h0] at hcd
      have ha : (0 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk (α.base uz)) :=
        ringKrullDim_nonneg_of_nontrivial
      have hb : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure ({α.base uz} : Set Y)) := by
        have : Nonempty (TopologicalSpace.IrreducibleCloseds ↥(closure ({α.base uz} : Set Y))) :=
          ⟨⟨closure {⟨_, subset_closure rfl⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
        exact Order.krullDim_nonneg
      apply hnd
      apply le_antisymm _ ha
      calc ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩))
          ≤ ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) +
              topologicalKrullDim ↥(closure ({α.base uz} : Set Y)) :=
            le_add_of_nonneg_right hb
        _ = ((0 : ℕ) : WithBot ℕ∞) := hcd
        _ = 0 := rfl
    subst hOeq
    have hc : ∀ x : k, cK x ∈ A.comap (α.functionFieldMap hdom) := fun x => by
      rw [ValuationSubring.mem_comap]
      rw [hscalar]
      exact hkA x
    obtain ⟨g, hg, hgi⟩ := ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg cK
      (A.comap (α.functionFieldMap hdom)) hc (d := nY - 1) (by exact hTR)
    refine ⟨nY - 1, ?_, g, hg,
      fun Q hQ => ValuationSubring.eq_zero_of_valuation_eval2_lt_one cK _ hc g hg hgi Q hQ⟩
    rw [hdimY]; congr 1; exact_mod_cast Nat.sub_add_cancel hnY1
  refine ⟨O, hO, ℓ₀, hℓ₀, d, hd, g, hg, hind, φ ≫ e.inv, ?_, ?_⟩
  · have : IsLocalHom φ.hom := hφloc
    change IsLocalHom (e.inv.hom.comp φ.hom)
    exact RingHom.isLocalHom_comp _ _
  · rw [Spec.map_comp, Category.assoc, hφ,
      Scheme.Opens.fromSpecStalkOfMem, Category.assoc]
    exact congrArg
      (fun q : (U : Scheme.{u}).presheaf.stalk uz ⟶ X.presheaf.stalk z =>
        Spec.map q ≫ (U : Scheme.{u}).fromSpecStalk uz ≫ α)
      (asIso_inv (U.ι.stalkMap uz))

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace ValuativeProperness

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace Boundary
open AlgebraicGeometry

theorem exists_notMem {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [hV : Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    (hτι : ι ≫ τ = V.ι) :
    ∃ x : P, x ∉ D := by
  by_contra hall
  have hDtop : D = ⊤ := top_unique fun x _ => by
    by_contra hx
    exact hall ⟨x, hx⟩
  have : IsIso D.ι := by
    rw [hDtop]
    exact inferInstanceAs (IsIso (Scheme.topIso P).hom)
  have : IsProper (D.ι ≫ p) := inferInstance
  have : IsProper (τ ≫ f) := hτ ▸ inferInstance
  have : Surjective τ := by
    refine ⟨fun y => ?_⟩
    have hcl : IsClosed (Set.range τ.base) :=
      τ.isClosedMap.isClosed_range
    have hdense : Dense (Set.range τ.base) := by
      have hVsub : (V : Set X) ⊆ Set.range τ.base := by
        intro z hz
        refine ⟨ι.base ⟨z, hz⟩, ?_⟩
        change (ι ≫ τ).base ⟨z, hz⟩ = z
        rw [hτι]
        rfl
      have hVne : (V : Set X).Nonempty := by
        obtain ⟨v⟩ := hV
        exact ⟨v.1, v.2⟩
      have hVdense : Dense (V : Set X) := V.2.dense hVne
      exact hVdense.mono hVsub
    have : Set.range τ.base = Set.univ := by
      rw [← hcl.closure_eq, hdense.closure_eq]
    obtain ⟨z, hz⟩ := (Set.eq_univ_iff_forall.mp this) y
    exact ⟨z, hz⟩
  have : UniversallyClosed f := UniversallyClosed.of_comp_surjective τ f
  exact hX ⟨⟩

end Boundary

end ValuativeProperness
end SchemeTheory

namespace AlgebraicGeometry

open SchemeTheory.ValuativeProperness.Boundary

open SchemeTheory.ValuativeProperness.Transcendence

theorem
    exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : X.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u})),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧ ι' ≫ (π ∣_ D) ≫ τ = V'.ι ∧
      ∃ w : P', w ∉ (π ⁻¹ᵁ D : Set P') ∧ ringKrullDim (P'.presheaf.stalk w) = 1 := by
  classical
  obtain ⟨x, hxD⟩ := exists_notMem f hX p D τ hτ V ι hτι
  obtain ⟨Ua, hUa, hxUa, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := P) (x := x) (U := ⊤) trivial
  have hUane : Nonempty Ua := ⟨⟨x, hxUa⟩⟩
  have hηD : genericPoint P ∈ D := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    have hmem : (ι.base v).1 ∈ (D : Set P) := (ι.base v).2
    exact ((genericPoint_spec P).mem_open_set_iff D.2).mpr ⟨_, Set.mem_univ _, hmem⟩
  have hxη : x ≠ genericPoint P := fun h => hxD (h ▸ hηD)
  set A := Γ(P, Ua) with hA
  let 𝔭 : PrimeSpectrum A := hUa.primeIdealOf ⟨x, hxUa⟩
  have h𝔭 : 𝔭.asIdeal ≠ ⊥ := by
    intro hbot
    apply hxη
    have h1 : hUa.primeIdealOf ⟨x, hxUa⟩ =
        hUa.primeIdealOf ⟨genericPoint P,
          ((genericPoint_spec P).mem_open_set_iff Ua.2).mpr ⟨x, Set.mem_univ _, hxUa⟩⟩ := by
      rw [hUa.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hbot
    have h2 := congrArg hUa.fromSpec h1
    rw [hUa.fromSpec_primeIdealOf, hUa.fromSpec_primeIdealOf] at h2
    exact h2
  let algA : Algebra k A := p.sectionsAlgebra Ua
  have : Algebra.FiniteType k A := chart_finiteType p hUa
  let algK : Algebra k P.functionField := (baseToFunctionField p).toAlgebra
  have : IsScalarTower k A P.functionField := isScalarTower_chart_ff p Ua
  have : IsFractionRing A P.functionField :=
    functionField_isFractionRing_of_isAffineOpen P Ua hUa
  have : 𝔭.asIdeal.IsPrime := 𝔭.2
  obtain ⟨O, d, g, hOtop, hAO, hcen, hd, hgO, hind⟩ :=
    Ideal.exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType k P.functionField
      𝔭.asIdeal h𝔭
  let φ : A →+* O := (algebraMap A P.functionField).codRestrict O hAO
  have hφ : (algebraMap O P.functionField).comp φ = algebraMap A P.functionField := by
    ext a; rfl
  let ℓ₀ : Spec (CommRingCat.of O) ⟶ P := Spec.map (CommRingCat.ofHom φ) ≫ hUa.fromSpec
  have hℓ₀ : Spec.map (CommRingCat.ofHom (algebraMap O P.functionField)) ≫ ℓ₀ =
      P.fromSpecStalk (genericPoint P) := by
    have hη : genericPoint P ∈ Ua :=
      ((genericPoint_spec P).mem_open_set_iff Ua.2).mpr ⟨x, Set.mem_univ _, hxUa⟩
    rw [← hUa.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk]
    change Spec.map _ ≫ Spec.map _ ≫ hUa.fromSpec = _
    rw [← Spec.map_comp_assoc]
    congr 2
  let xO : Spec (.of O) := IsLocalRing.closedPoint O
  have hℓ₀x : ℓ₀.base (xO) = x := by
    change hUa.fromSpec ((Spec.map (CommRingCat.ofHom φ)).base (xO)) = x
    have hpt : (Spec.map (CommRingCat.ofHom φ)).base (xO) = 𝔭 := by
      rw [Spec.map_apply]
      refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
      change φ a ∈ IsLocalRing.maximalIdeal O ↔ a ∈ 𝔭.asIdeal
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hcen a
    rw [hpt]
    exact hUa.fromSpec_primeIdealOf ⟨x, hxUa⟩
  have hd' : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim P := by
    rw [hd]
    exact (AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral p
      hUa ⟨x, hxUa⟩).symm
  have hind' : ∀ Q : MvPolynomial (Fin d) k,
      O.valuation (Q.eval₂ ((P.presheaf.germ ⊤ (genericPoint P) trivial).hom.comp
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0 := by
    intro Q hQ
    apply hind Q
    rwa [MvPolynomial.aeval_def]
  obtain ⟨P₁, β, U, s, ℓ, y', hP₁, hβ, hUne, hs, hsβ, hsrange, hℓβ, hℓy', hdim⟩ :=
    AlgebraicGeometry.exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField
      k p O hOtop ℓ₀ hℓ₀ d hd' g hgO hind'
  have : IsIntegral P₁ := hP₁
  have : IsProper β := hβ
  have : IsOpenImmersion s := hs
  change ℓ.base xO = y' at hℓy'
  have hβy' : β.base y' = x := by
    rw [← hℓy']
    exact (congrArg (fun q : Spec (.of O) ⟶ P => q xO) hℓβ).trans hℓ₀x
  obtain ⟨P', ν, hP', hnorm, hfin, hsurj, hdimeq, hiso⟩ :=
    AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
      k (β ≫ p)
  have : IsIntegral P' := hP'
  have : IsFinite ν := hfin
  let π : P' ⟶ P := ν ≫ β
  have hπ : IsProper π := inferInstance
  obtain ⟨w, hw⟩ := hsurj y'
  have hwdim : ringKrullDim (P'.presheaf.stalk w) = 1 := by rw [hdimeq w, hw, hdim]
  have hwD : w ∉ (π ⁻¹ᵁ D : Set P') := by
    intro hmem
    apply hxD
    have : π.base w ∈ (D : Set P) := hmem
    rwa [show π.base w = x by
      change (ν ≫ β).base w = x
      rw [Scheme.Hom.comp_apply, hw, hβy']] at this
  let U₁ : P₁.Opens := s.opensRange
  have hU₁norm : ∀ z ∈ U₁, IsIntegrallyClosed (P₁.presheaf.stalk z) := by
    rintro z ⟨u, rfl⟩
    have : IsIntegrallyClosed (P.presheaf.stalk (U.ι u)) := hn _
    have h1 : IsIntegrallyClosed ((U : Scheme.{u}).presheaf.stalk u) :=
      IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap u)).commRingCatIsoToRingEquiv
    have e : (U : Scheme.{u}).presheaf.stalk u ≅ P₁.presheaf.stalk (s.base u) :=
      (asIso (s.stalkMap u)).symm
    exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv
  have hisoU₁ : IsIso (ν ∣_ U₁) := hiso U₁ hU₁norm
  let t : (U : Scheme.{u}) ⟶ P' := s.isoOpensRange.hom ≫ inv (ν ∣_ U₁) ≫ (ν ⁻¹ᵁ U₁).ι
  have ht : IsOpenImmersion t := inferInstance
  have htπ : t ≫ π = U.ι := by
    change (s.isoOpensRange.hom ≫ inv (ν ∣_ U₁) ≫ (ν ⁻¹ᵁ U₁).ι) ≫ ν ≫ β = U.ι
    simp only [Category.assoc]
    rw [← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, hsβ]
  let jP : (V : Scheme.{u}) ⟶ P := ι ≫ D.ι
  have : IsOpenImmersion jP := inferInstance
  let W : (V : Scheme.{u}).Opens := jP ⁻¹ᵁ U
  let V' : X.Opens := V.ι ''ᵁ W
  have hV'ne : Nonempty (V' : Scheme.{u}) := by
    have hr : IsOpen (Set.range jP.base) := jP.isOpenEmbedding.isOpen_range
    have hrne : (Set.range jP.base).Nonempty := by
      obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
      exact ⟨_, v, rfl⟩
    obtain ⟨z, hzU, ⟨v, rfl⟩⟩ := nonempty_preirreducible_inter U.2 hr hUne hrne
    have hvW : v ∈ W := hzU
    exact ⟨⟨V.ι.base v, ⟨v, hvW, rfl⟩⟩⟩
  let e : (V' : Scheme.{u}) ⟶ (W : Scheme.{u}) := (V.ι.isoImage W).inv
  have he : e ≫ W.ι ≫ V.ι = V'.ι := Scheme.Hom.isoImage_inv_ι V.ι W
  let ι'₀ : (V' : Scheme.{u}) ⟶ P' := e ≫ (jP ∣_ U) ≫ t
  have hι'₀ : IsOpenImmersion ι'₀ := inferInstance
  have hι'₀π : ι'₀ ≫ π = e ≫ W.ι ≫ jP := by
    change (e ≫ (jP ∣_ U) ≫ t) ≫ π = e ≫ W.ι ≫ jP
    simp only [Category.assoc]
    rw [htπ, morphismRestrict_ι]
  have hrange : Set.range ι'₀.base ⊆ Set.range (π ⁻¹ᵁ D).ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change π.base (ι'₀.base y) ∈ D
    rw [← Scheme.Hom.comp_apply, hι'₀π]
    change (D.ι.base (ι.base (W.ι.base (e.base y)))) ∈ D
    exact (ι.base (W.ι.base (e.base y))).2
  let ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u}) := IsOpenImmersion.lift (π ⁻¹ᵁ D).ι ι'₀ hrange
  have hι'fac : ι' ≫ (π ⁻¹ᵁ D).ι = ι'₀ := IsOpenImmersion.lift_fac _ _ _
  have hι' : IsOpenImmersion ι' := by
    have : IsOpenImmersion (ι' ≫ (π ⁻¹ᵁ D).ι) := hι'fac ▸ hι'₀
    exact IsOpenImmersion.of_comp ι' (π ⁻¹ᵁ D).ι
  have hsec : ι' ≫ (π ∣_ D) ≫ τ = V'.ι := by
    have h1 : ι' ≫ (π ∣_ D) = e ≫ W.ι ≫ ι := by
      rw [← cancel_mono D.ι]
      simp only [Category.assoc]
      rw [morphismRestrict_ι, ← Category.assoc ι', hι'fac, hι'₀π]
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
    rw [hτι]
    exact he
  exact ⟨P', π, V', ι', hP', hnorm, hπ, hV'ne, hι', hsec, w, hwD, hwdim⟩

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

theorem
    exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (Y' : Scheme.{u}) (fY' : Y' ⟶ Spec (.of k)) (_ : IsIntegral Y') (_ : IsProper fY')
      (β : Y' ⟶ Y) (_ : β ≫ fY = fY') (W : Y.Opens) (_ : Dense (W : Set ↥Y)) (_ : IsIso (β ∣_ W))
      (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U')
      (α' : (U' : Scheme.{u}) ⟶ Y') (_ : α' ≫ β = X.homOfLE hU' ≫ α),
      ringKrullDim (Y'.presheaf.stalk (α'.base ⟨z, hzU'⟩)) = 1 := by
  obtain ⟨O, hO, ℓ₀, hℓ₀, d, hd, g, hgO, hind, φ, hφloc, hφ⟩ :=
    exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
      fX fY U α hα hdom z hzU hz₁ hzn hnd
  have : LocallyOfFiniteType fY := inferInstance
  obtain ⟨Y', β, W, s, ℓ, y', hY'i, hβ, hWne, hs, hsβ, hsr, hℓβ, hℓy', hdim⟩ :=
    exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField
      k fY O hO ℓ₀ hℓ₀ d hd
      g hgO hind
  have : IsIntegral Y' := hY'i
  have : IsProper β := hβ
  have : IsOpenImmersion s := hs
  have hβW : IsIso (β ∣_ W) :=
    isIso_morphismRestrict_of_isOpenImmersion_of_range_eq β W s hsβ hsr
  have : LocallyOfFiniteType β := inferInstance
  have : X.IsGermInjectiveAt z := inferInstance
  have : IsLocalHom φ.hom := hφloc
  obtain ⟨U', hU', hzU', α', hα'β, hα'z⟩ :=
    AlgebraicGeometry.exists_opens_comp_eq_base_eq_of_isLocalHom U α z hzU β ℓ₀ ℓ hℓβ φ hφ
  refine ⟨Y', β ≫ fY, hY'i, inferInstance, β, rfl, W, ?_, hβW, U', hU', hzU', α', hα'β, ?_⟩
  · exact W.2.dense hWne
  · rw [hα'z, hℓy']; exact hdim

end AlgebraicGeometry
end

end Src_DotTwoChevalleyPort011

section Src_DotTwoNeronPort215

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_hasDevissageStep

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace G5B

universe u

section AnnIdealPMod

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

def annIdealSubAff (I : V.IdealSheafData) (F : OModulePresheaf π)
    (W : V.affineOpens) : Submodule Γ(V, W.1) (F.obj W.1) :=
  { carrier := {x | ∀ a ∈ I.ideal W, a • x = 0}, add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
    zero_mem' := fun a _ => smul_zero a
    smul_mem' := fun c x hx a ha => by rw [smul_comm, hx a ha, smul_zero] }

def annIdealSub (I : V.IdealSheafData) (F : OModulePresheaf π) (U : V.Opens) :
    Submodule R (F.obj U) :=
  ⨅ (W : V.affineOpens) (hW : W.1 ≤ U),
    letI := (Scheme.TwoAffineOpenCover.algebraOfHom π W.1).toModule; haveI := F.isScalarTower W.1
    Submodule.comap (F.res hW) ((annIdealSubAff π I F W).restrictScalars R)

theorem mem_annIdealSub (I : V.IdealSheafData) (F : OModulePresheaf π) (U : V.Opens)
    (x : F.obj U) :
    x ∈ annIdealSub π I F U
      ↔ ∀ (W : V.affineOpens) (hW : W.1 ≤ U), ∀ a ∈ I.ideal W, a • F.res hW x = 0 := by
  simp only [annIdealSub, Submodule.mem_iInf, Submodule.mem_comap,
    Submodule.restrictScalars_mem]
  rfl

theorem annIdealSub_res (I : V.IdealSheafData) (F : OModulePresheaf π)
    {U U' : V.Opens} (h : U ≤ U') (x : F.obj U')
    (hx : x ∈ annIdealSub π I F U') :
    F.res h x ∈ annIdealSub π I F U := by
  rw [mem_annIdealSub] at hx ⊢
  intro W hW a ha
  rw [← LinearMap.comp_apply, ← F.res_comp]
  exact hx W (hW.trans h) a ha

theorem annIdealSub_Γsmul (I : V.IdealSheafData) (F : OModulePresheaf π)
    (U : V.Opens) (c : Γ(V, U)) (x : F.obj U)
    (hx : x ∈ annIdealSub π I F U) :
    c • x ∈ annIdealSub π I F U := by
  rw [mem_annIdealSub] at hx ⊢
  intro W hW a ha
  rw [F.res_smul, smul_comm, hx W hW a ha, smul_zero]

def annIdealPMod (I : V.IdealSheafData) (F : OModulePresheaf π) : OModulePresheaf π where
  obj U := annIdealSub π I F U
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U :=
    letI := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; haveI := F.isScalarTower U
    { smul := fun c x => ⟨c • x.1, annIdealSub_Γsmul π I F U c x.1 x.2⟩
      one_smul := fun x => Subtype.ext (one_smul _ x.1)
      mul_smul := fun a b x => Subtype.ext (mul_smul a b x.1)
      smul_zero := fun a => Subtype.ext (smul_zero a)
      smul_add := fun a x y => Subtype.ext (smul_add a x.1 y.1), add_smul := fun a b x => Subtype.ext (add_smul a b x.1)
      zero_smul := fun x => Subtype.ext (zero_smul _ x.1) }
  isScalarTower U := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; have := F.isScalarTower U
    let : Module Γ(V, U) (annIdealSub π I F U) :=
      { smul := fun c x => ⟨c • x.1, annIdealSub_Γsmul π I F U c x.1 x.2⟩
        one_smul := fun x => Subtype.ext (one_smul _ x.1)
        mul_smul := fun a b x => Subtype.ext (mul_smul a b x.1)
        smul_zero := fun a => Subtype.ext (smul_zero a)
        smul_add := fun a x y => Subtype.ext (smul_add a x.1 y.1), add_smul := fun a b x => Subtype.ext (add_smul a b x.1)
        zero_smul := fun x => Subtype.ext (zero_smul _ x.1) }
    exact ⟨fun r a x => Subtype.ext (smul_assoc r a x.1)⟩
  res {U U'} h := LinearMap.codRestrict (annIdealSub π I F U)
    ((F.res h).comp (annIdealSub π I F U').subtype)
    (fun x => annIdealSub_res π I F h x.1 x.2)
  res_smul {U U'} h a x := Subtype.ext (F.res_smul h a x.1)
  res_refl U := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (F.res_refl U) x.1)
  res_comp h h' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (F.res_comp h h') x.1)

theorem annIdealSub_affine (I : V.IdealSheafData) (F : OModulePresheaf π)
    (U : V.affineOpens) (x : F.obj U.1) :
    x ∈ annIdealSub π I F U.1 ↔ ∀ a ∈ I.ideal U, a • x = 0 := by
  rw [mem_annIdealSub]
  refine ⟨fun h a ha => ?_, fun h W hW a ha => ?_⟩
  · have := h U le_rfl a ha
    rwa [LinearMap.congr_fun (F.res_refl U.1) x] at this
  · have ha' : a ∈ (I.ideal U).map (V.presheaf.map (homOfLE hW).op).hom := I.map_ideal hW ▸ ha
    refine Submodule.span_induction (fun c hc => ?_) (zero_smul _ _)
      (fun y z _ _ hy hz => by rw [add_smul, hy, hz, add_zero])
      (fun c y _ hy => by rw [smul_eq_mul, mul_smul, hy, smul_zero]) ha'
    obtain ⟨b, hb, rfl⟩ := hc
    exact (F.res_smul hW b x).symm.trans (by rw [h b hb]; exact map_zero _)

theorem vanishingIdeal_ideal_eq_top (Z : Closeds V) (U : V.affineOpens)
    (hU : ((U : V.Opens) : Set V) ∩ Z = ∅) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal U = ⊤ := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine top_unique fun a _ => (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun p hp => ?_
  exact absurd (Set.mem_inter (U.2.range_fromSpec ▸ Set.mem_range_self p)
    (Set.mem_preimage.mp hp)) (Set.eq_empty_iff_forall_notMem.mp hU _)

theorem annIdealPMod_suppIn (Z : Closeds V) (F : OModulePresheaf π) :
    OModulePresheaf.SupportedIn
      (annIdealPMod π (Scheme.IdealSheafData.vanishingIdeal Z) F) Z := by
  intro U hU
  refine ⟨fun x y => Subtype.ext ?_⟩
  have htop := vanishingIdeal_ideal_eq_top Z U hU
  have hx := (annIdealSub_affine π _ F U x.1).mp x.2 1 (htop ▸ Submodule.mem_top)
  have hy := (annIdealSub_affine π _ F U y.1).mp y.2 1 (htop ▸ Submodule.mem_top)
  rw [one_smul] at hx hy; rw [hx, hy]

theorem annIdealPMod_isQCF [IsLocallyNoetherian V]
    (I : V.IdealSheafData) (F : OModulePresheaf π) (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (annIdealPMod π I F) := fun U f => by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  have := IsLocallyNoetherian.component_noetherian U
  let ρ := (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom
  refine ⟨fun x => ?_, fun y hy => (hFq U f).2 y.1 (congrArg Subtype.val hy) |>.imp
    fun n hn => Subtype.ext hn⟩
  obtain ⟨n, y', hy'⟩ := (hFq U f).1 x.1
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (I.ideal U) : (I.ideal U).FG)
  have hres0 : ∀ a ∈ (I.ideal U), F.res (V.basicOpen_le f) (a • y') = 0 := fun a ha => by
    have h0 : (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom a • (x.1 : F.obj _) = 0 :=
      (annIdealSub_affine π I F (V.affineBasicOpen f) x.1).mp x.2 (ρ a)
        (I.map_ideal (U := V.affineBasicOpen f) (V.basicOpen_le f) ▸ Ideal.mem_map_of_mem ρ ha)
    rw [F.res_smul, hy', smul_comm, h0, smul_zero]
  choose Ma hMa using fun a : s => (hFq U f).2 (a.1 • y') (hres0 a.1 (hs ▸ Ideal.subset_span a.2))
  refine ⟨s.attach.sup Ma + n, ⟨f ^ s.attach.sup Ma • y',
    (annIdealSub_affine π I F U _).mpr fun a ha => ?_⟩, Subtype.ext ?_⟩
  · rw [← hs] at ha
    refine Submodule.span_induction (fun b hb => ?_) (by rw [zero_smul])
      (fun b₁ b₂ _ _ h₁ h₂ => by rw [add_smul, h₁, h₂, add_zero])
      (fun d b _ hb => by rw [smul_eq_mul, mul_smul, hb, smul_zero]) ha
    rw [smul_comm, ← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_attach s ⟨b, hb⟩)),
      pow_add, mul_smul, hMa ⟨b, hb⟩, smul_zero]
  · change F.res (V.basicOpen_le f) (f ^ s.attach.sup Ma • y') = ρ (f ^ (s.attach.sup Ma + n)) • x.1
    rw [F.res_smul, hy']
    change ρ (f ^ s.attach.sup Ma) • ρ (f ^ n) • (x.1 : F.obj _) = ρ (f ^ (s.attach.sup Ma + n)) •
      x.1
    rw [← mul_smul, ← map_mul, ← pow_add]

end AnnIdealPMod

section AnnPull

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable (Z : Closeds V) (F : OModulePresheaf π)

abbrev subschemeInc := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι


abbrev G₂ : OModulePresheaf π := annIdealPMod π (Scheme.IdealSheafData.vanishingIdeal Z) F

theorem G₂_ann (U : V.affineOpens) (x : (G₂ π Z F).obj U.1)
    (a : Γ(V, U.1)) (ha : a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U) : a • x.1 = 0 :=
  (annIdealSub_affine π (Scheme.IdealSheafData.vanishingIdeal Z) F U x.1).mp x.2 a ha

theorem G₂_cf_id (U : V.affineOpens) (f c : Γ(V, U.1))
    (hfc : (1 : Γ(V, U.1)) - c * f ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U)
    (x : (G₂ π Z F).obj U.1) (k : ℕ) : (c * f) ^ k • x.1 = x.1 := by
  have hcf : (c * f) • x.1 = x.1 := by
    have h0 := G₂_ann π Z F U x _ hfc
    rw [sub_smul, one_smul, sub_eq_zero] at h0; exact h0.symm
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ, mul_smul, hcf, ih]

theorem G₂_res_bij_basicOpen [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) (U : V.affineOpens) (f : Γ(V, U.1))
    (hf : ((U : V.Opens) : Set V) ∩ Z ⊆ V.basicOpen f) :
    Function.Bijective
      ((G₂ π Z F).res (U := (V.affineBasicOpen f).1) (V.basicOpen_le f)) := by
  obtain ⟨c, hfc⟩ : ∃ c, (1 : Γ(V, U.1)) - c * f ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U := by
    have htop : ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U ⊔ Ideal.span {f} = ⊤ := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      by_contra habs
      obtain ⟨m, hmax, hle⟩ := Ideal.exists_le_maximal _ habs
      set p : PrimeSpectrum Γ(V, U.1) := ⟨m, hmax.isPrime⟩
      have hpS : p ∈ U.2.fromSpec ⁻¹' (Z : Set V) := by
        have hScl : IsClosed (U.2.fromSpec ⁻¹' (Z : Set V)) :=
          Z.2.preimage U.2.fromSpec.continuous
        have key : PrimeSpectrum.zeroLocus
            (↑(PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set V))) : Set Γ(V, U.1))
            = U.2.fromSpec ⁻¹' (Z : Set V) :=
          (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans hScl.closure_eq
        exact key ▸ fun a ha => hle (Ideal.mem_sup_left ha)
      have hDf : p ∈ U.2.fromSpec ⁻¹ᵁ V.basicOpen f :=
        hf ⟨U.2.range_fromSpec ▸ Set.mem_range_self p, Set.mem_preimage.mp hpS⟩
      exact (PrimeSpectrum.mem_basicOpen f p).mp (U.2.fromSpec_preimage_basicOpen f ▸ hDf)
        (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (htop ▸ (Submodule.mem_top : (1 : Γ(V, U.1)) ∈ _))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨c, by rw [show (1 : Γ(V, U.1)) - c * f = a from by linear_combination -hab]; exact ha⟩
  refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
  · have hres0 : F.res (V.basicOpen_le f) (x.1 - y.1) = 0 := by
      have hval := congrArg Subtype.val hxy
      rw [map_sub, sub_eq_zero]; exact hval
    obtain ⟨M, hM⟩ := (hFq U f).2 (x.1 - y.1) hres0
    have hid : (c * f) ^ M • (x.1 - y.1) = x.1 - y.1 :=
      G₂_cf_id π Z F U f c hfc ⟨x.1 - y.1, sub_mem x.2 y.2⟩ M
    rw [← sub_eq_zero, ← hid, mul_pow, mul_smul, hM, smul_zero]
  · have := IsLocallyNoetherian.component_noetherian U
    let : Module Γ(V, V.basicOpen f) (F.obj (V.affineBasicOpen f).1) := F.moduleSections
      (V.basicOpen f)
    let ρ := (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom
    obtain ⟨n, z, hz⟩ := (hFq U f).1 y.1
    have hres0 : ∀ a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U, F.res (V.basicOpen_le f) (a • z) = 0 := fun a ha => by
      have hρa : ρ a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal (V.affineBasicOpen f) :=
        ((Scheme.IdealSheafData.vanishingIdeal Z)).map_ideal (U := V.affineBasicOpen f) (V := U) (V.basicOpen_le f)
          ▸ Ideal.mem_map_of_mem ρ ha
      rw [F.res_smul, hz]
      exact G₂_ann π Z F (V.affineBasicOpen f)
        ⟨ρ (f ^ n) • y.1, annIdealSub_Γsmul π (Scheme.IdealSheafData.vanishingIdeal Z) F _ (ρ (f ^ n)) y.1 y.2⟩
        (ρ a) hρa
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U) : (((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U).FG)
    choose Ma hMa using fun a : s =>
      (hFq U f).2 (a.1 • z) (hres0 a.1 (hs ▸ Ideal.subset_span a.2))
    set M := s.attach.sup Ma
    have hzann : ∀ a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U, a • (f ^ M • z) = 0 := fun a ha => by
      rw [← hs] at ha
      refine Submodule.span_induction (fun b hb => ?_) (by rw [zero_smul])
        (fun b₁ b₂ _ _ h₁ h₂ => by rw [add_smul, h₁, h₂, add_zero])
        (fun d b _ hb => by rw [smul_eq_mul, mul_smul, hb, smul_zero]) ha
      have hle : Ma ⟨b, hb⟩ ≤ M := Finset.le_sup (Finset.mem_attach s ⟨b, hb⟩)
      rw [smul_comm, ← Nat.sub_add_cancel hle, pow_add, mul_smul, hMa ⟨b, hb⟩, smul_zero]
    have hfMz : f ^ M • z ∈ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1 :=
      (annIdealSub_affine π (Scheme.IdealSheafData.vanishingIdeal Z) F U (f ^ M • z)).mpr hzann
    refine ⟨⟨c ^ (M + n) • (f ^ M • z),
      annIdealSub_Γsmul π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1 _ _ hfMz⟩, Subtype.ext ?_⟩
    have hfcD : (1 : Γ(V, V.basicOpen f)) - ρ c * ρ f ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal (V.affineBasicOpen f) := by
      have h' := ((Scheme.IdealSheafData.vanishingIdeal Z)).map_ideal (U := V.affineBasicOpen f) (V := U) (V.basicOpen_le f)
        ▸ Ideal.mem_map_of_mem ρ hfc
      rwa [map_sub, map_one, map_mul] at h'
    change F.res (V.basicOpen_le f) (c ^ (M + n) • (f ^ M • z)) = y.1
    rw [F.res_smul, F.res_smul, hz]
    change ρ (c ^ (M + n)) • ρ (f ^ M) • ρ (f ^ n) • y.1 = y.1
    rw [map_pow, map_pow, map_pow, ← mul_smul, ← mul_smul, mul_assoc, ← pow_add, ← mul_pow]
    exact G₂_cf_id π Z F (V.affineBasicOpen f) (ρ f) (ρ c) hfcD y (M + n)

theorem G₂_res_bij_basicOpen' [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) (U : V.affineOpens) (f : Γ(V, U.1))
    (hf : ((U : V.Opens) : Set V) ∩ Z ⊆ V.basicOpen f) {W : V.Opens}
    (hW : W = V.basicOpen f) (hWle : W ≤ U.1) :
    Function.Bijective ((G₂ π Z F).res (U := W) hWle) := by
  subst hW; exact G₂_res_bij_basicOpen π Z F hFq U f hf

theorem G₂_res_bij [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) {U U' : V.affineOpens} (hle : U'.1 ≤ U.1)
    (hdisj : (((U : V.Opens) : Set V) \ U'.1) ∩ Z = ∅) :
    Function.Bijective ((G₂ π Z F).res (U := U'.1) (U' := U.1) hle) := by
  set C : Opens (PrimeSpectrum Γ(V, U.1)) := U.2.fromSpec ⁻¹ᵁ U'.1
  set Cc : Set (PrimeSpectrum Γ(V, U.1)) := (↑C)ᶜ
  have hScl : IsClosed (U.2.fromSpec ⁻¹' (Z : Set V)) := Z.2.preimage U.2.fromSpec.continuous
  have hzl : PrimeSpectrum.zeroLocus
      (↑(PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set V))) : Set Γ(V, U.1))
      = U.2.fromSpec ⁻¹' (Z : Set V) :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans hScl.closure_eq
  have hzlC : PrimeSpectrum.zeroLocus
      (↑(PrimeSpectrum.vanishingIdeal Cc) : Set Γ(V, U.1)) = Cc :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans C.2.isClosed_compl.closure_eq
  have htop : PrimeSpectrum.vanishingIdeal Cc ⊔ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U = ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    by_contra habs
    obtain ⟨m, hmax, hmle⟩ := Ideal.exists_le_maximal _ habs
    set p : PrimeSpectrum Γ(V, U.1) := ⟨m, hmax.isPrime⟩
    have hpZ : p ∈ U.2.fromSpec ⁻¹' (Z : Set V) :=
      hzl ▸ fun a ha => hmle (Ideal.mem_sup_right ha)
    have hpCc : p ∈ Cc := hzlC ▸ fun a ha => hmle (Ideal.mem_sup_left ha)
    exact Set.eq_empty_iff_forall_notMem.mp hdisj (U.2.fromSpec p)
      ⟨⟨U.2.range_fromSpec ▸ Set.mem_range_self p, fun h => hpCc h⟩, Set.mem_preimage.mp hpZ⟩
  obtain ⟨j, hj, a, ha, hja⟩ := Submodule.mem_sup.mp
    (htop ▸ (Submodule.mem_top : (1 : Γ(V, U.1)) ∈ _))
  have hjU' : V.basicOpen j ≤ U'.1 := fun x hx => by
    obtain ⟨p, rfl⟩ : x ∈ Set.range U.2.fromSpec :=
      U.2.range_fromSpec ▸ (V.basicOpen_le j hx)
    have hp : p ∈ PrimeSpectrum.basicOpen j :=
      U.2.fromSpec_preimage_basicOpen j ▸ (hx : p ∈ U.2.fromSpec ⁻¹ᵁ V.basicOpen j)
    by_contra hpc
    exact (PrimeSpectrum.mem_basicOpen j p).mp hp
      ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hj p hpc)
  have hfZ : ((U : V.Opens) : Set V) ∩ Z ⊆ V.basicOpen j := fun x ⟨hxU, hxZ⟩ => by
    obtain ⟨p, rfl⟩ := U.2.range_fromSpec ▸ hxU
    have hap : a ∈ p.asIdeal := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at ha
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha p (Set.mem_preimage.mpr hxZ)
    have hjp : j ∉ p.asIdeal := fun hjp =>
      p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (hja ▸ p.asIdeal.add_mem hjp hap) isUnit_one)
    change p ∈ U.2.fromSpec ⁻¹ᵁ V.basicOpen j
    rw [U.2.fromSpec_preimage_basicOpen j]
    exact (PrimeSpectrum.mem_basicOpen j p).mpr hjp
  let j' := (V.presheaf.map (homOfLE hle).op).hom j
  have heq : V.basicOpen j' = V.basicOpen j :=
    (Scheme.basicOpen_res _ _ _).trans (inf_eq_right.mpr hjU')
  have hfZ' : ((U' : V.Opens) : Set V) ∩ Z ⊆ V.basicOpen j' :=
    fun x ⟨hxU', hxZ⟩ => heq.symm ▸ hfZ ⟨hle hxU', hxZ⟩
  have h1 : Function.Bijective
      ((G₂ π Z F).res (U := V.basicOpen j) (V.basicOpen_le j)) :=
    G₂_res_bij_basicOpen' π Z F hFq U j hfZ rfl (V.basicOpen_le j)
  have h2 : Function.Bijective
      ((G₂ π Z F).res (U := V.basicOpen j) (U' := U'.1) hjU') :=
    G₂_res_bij_basicOpen' π Z F hFq U' j' hfZ' heq.symm hjU'
  have hcomp : ⇑((G₂ π Z F).res (U := V.basicOpen j) (V.basicOpen_le j))
      = ⇑((G₂ π Z F).res hjU') ∘ ⇑((G₂ π Z F).res hle) := by
    rw [← LinearMap.coe_comp]
    exact congrArg _ ((G₂ π Z F).res_comp hjU' hle)
  exact (h2.of_comp_iff' _).mp (hcomp ▸ h1)
abbrev G₂_modZ (U : V.affineOpens) :
    Module Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, (subschemeInc Z) ⁻¹ᵁ U.1) ((G₂ π Z F).obj U.1) := by
  letI : SMul Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, (subschemeInc Z) ⁻¹ᵁ U.1) ((G₂ π Z F).obj U.1) :=
    ⟨fun s x => ((((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U s).choose : Γ(V, U.1)) • x⟩
  refine Function.Surjective.moduleLeft (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1).hom
    (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U) fun c x => Subtype.ext ?_
  set c' := (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U ((((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1).hom c)).choose
  have hker : c' - c ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U := by
    rw [← ((Scheme.IdealSheafData.vanishingIdeal Z)).ker_subschemeι_app U, RingHom.mem_ker, map_sub,
      (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U _).choose_spec, sub_self]
  change c' • x.1 = c • x.1
  have := G₂_ann π Z F U x (c' - c) hker
  rwa [sub_smul, sub_eq_zero] at this

theorem G₂_modZ_smul (U : V.affineOpens) (c : Γ(V, U.1))
    (x : (G₂ π Z F).obj U.1) :
    letI := G₂_modZ π Z F U
    (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1).hom c • x = c • x := Subtype.ext <| by
  set c' := (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U ((((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1).hom c)).choose
  have hker : c' - c ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U := by
    rw [← ((Scheme.IdealSheafData.vanishingIdeal Z)).ker_subschemeι_app U, RingHom.mem_ker, map_sub,
      (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U _).choose_spec, sub_self]
  change c' • x.1 = c • x.1
  have := G₂_ann π Z F U x (c' - c) hker
  rwa [sub_smul, sub_eq_zero] at this

def annPullIdx (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens) : Type u :=
  { U : V.affineOpens // (subschemeInc Z) ⁻¹ᵁ U.1 ≤ W }
abbrev G₂_modZW (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens) (U : annPullIdx Z W) :
    Module Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, W) ((G₂ π Z F).obj U.1.1) :=
  letI := G₂_modZ π Z F U.1
  Module.compHom _ (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom

def annPullSub (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens) :
    Submodule R (∀ U : annPullIdx Z W, (G₂ π Z F).obj U.1.1) where
  carrier := {x | ∀ (U U' : annPullIdx Z W) (h : U.1.1 ≤ U'.1.1),
    (G₂ π Z F).res h (x U') = x U}; add_mem' := fun {x y} hx hy U U' h => by
    change (G₂ π Z F).res h (x U' + y U') = x U + y U
    rw [map_add, hx U U' h, hy U U' h]
  zero_mem' := fun U U' h => by
    change (G₂ π Z F).res h 0 = 0; exact map_zero _
  smul_mem' := fun c x hx U U' h => by
    change (G₂ π Z F).res h (c • x U') = c • x U
    rw [map_smul, hx U U' h]

theorem G₂_modZW_smul (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens)
    (U : annPullIdx Z W) (c : Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, W)) (ℓ : Γ(V, U.1.1))
    (hℓ : (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1.1).hom ℓ
      = (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom c)
    (x : (G₂ π Z F).obj U.1.1) :
    letI := G₂_modZW π Z F W U
    c • x = ℓ • x := by
  let := G₂_modZ π Z F U.1
  change (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom c • x = ℓ • x
  rw [← hℓ]; exact G₂_modZ_smul π Z F U.1 ℓ x

theorem annPullSub_Γsmul (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens) (c : Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, W))
    (x : ∀ U : annPullIdx Z W, (G₂ π Z F).obj U.1.1)
    (hx : x ∈ annPullSub π Z F W) :
    letI := fun U => G₂_modZW π Z F W U
    (fun U => c • x U) ∈ annPullSub π Z F W := fun U U' h => by
  let := fun V₀ => G₂_modZW π Z F W V₀
  obtain ⟨ℓ', hℓ'⟩ := ((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U'.1
    ((((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U'.2).op).hom c)
  have hnat : (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1.1).hom ((V.presheaf.map (homOfLE h).op).hom ℓ')
      = (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom c := by
    rw [← CommRingCat.comp_apply, ((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.naturality, CommRingCat.comp_apply, hℓ',
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  change (G₂ π Z F).res h (c • x U') = c • x U
  rw [G₂_modZW_smul π Z F W U' c ℓ' hℓ' (x U'),
    (G₂ π Z F).res_smul h ℓ' (x U'), hx U U' h,
    G₂_modZW_smul π Z F W U c _ hnat (x U)]
abbrev annPullΓmod (W : ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.Opens) :
    Module Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, W) (annPullSub π Z F W) :=
  letI := fun U => G₂_modZW π Z F W U
  letI : Module Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, W)
      (∀ U : annPullIdx Z W, (G₂ π Z F).obj U.1.1) :=
    Pi.module _ _ _
  { smul := fun c x => ⟨fun U => c • x.1 U, annPullSub_Γsmul π Z F W c x.1 x.2⟩
    one_smul := fun _x => Subtype.ext (funext fun _U => one_smul _ _)
    mul_smul := fun a b _x => Subtype.ext (funext fun _U => mul_smul a b _)
    smul_zero := fun a => Subtype.ext (funext fun _U => smul_zero a)
    smul_add := fun a _x _y => Subtype.ext (funext fun _U => smul_add a _ _), add_smul := fun a b _x => Subtype.ext (funext fun _U => add_smul a b _)
    zero_smul := fun _x => Subtype.ext (funext fun _U => zero_smul _ _) }

def annPullPMod : OModulePresheaf ((subschemeInc Z) ≫ π) where
  obj W := annPullSub π Z F W
  addCommGroup W := inferInstance
  module W := inferInstance
  moduleSections W := annPullΓmod π Z F W
  isScalarTower W := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom ((subschemeInc Z) ≫ π) W).toModule
    let := annPullΓmod π Z F W
    refine ⟨fun r c x => Subtype.ext (funext fun U => ?_)⟩
    let := G₂_modZW π Z F W U
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1.1).toModule
    have := (G₂ π Z F).isScalarTower U.1.1
    change (r • c) • x.1 U = r • (c • x.1 U)
    obtain ⟨ℓ, hℓ⟩ := ((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U.1
      ((((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom c)
    have hrℓ : (((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.app U.1.1).hom (r • ℓ)
        = (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE U.2).op).hom (r • c) := by
      let := Scheme.TwoAffineOpenCover.algebraOfHom π U.1.1
      let := Scheme.TwoAffineOpenCover.algebraOfHom ((subschemeInc Z) ≫ π) W
      let := Scheme.TwoAffineOpenCover.algebraOfHom ((subschemeInc Z) ≫ π) ((subschemeInc Z) ⁻¹ᵁ U.1.1)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hℓ]
      refine congrArg (· * _) (Eq.trans ?_
        (?_ : _ = algebraMap R Γ(((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme, (subschemeInc Z) ⁻¹ᵁ U.1.1) r).symm)
      · rw [Scheme.Hom.app_eq_appLE]
        exact OModulePresheaf.appLE_algebraMap ((subschemeInc Z)) U.1.1 r
      · exact (Scheme.TwoAffineOpenCover.restrictAlgHom ((subschemeInc Z) ≫ π) U.2).commutes r
    rw [G₂_modZW_smul π Z F W U (r • c) (r • ℓ) hrℓ (x.1 U),
      G₂_modZW_smul π Z F W U c ℓ hℓ (x.1 U), smul_assoc]
  res {W W'} h :=
    { toFun := fun x => ⟨fun U => x.1 ⟨U.1, U.2.trans h⟩,
        fun U U' hle => x.2 ⟨U.1, U.2.trans h⟩ ⟨U'.1, U'.2.trans h⟩ hle⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  res_smul {W W'} h c x := Subtype.ext (funext fun U => by
    let := G₂_modZW π Z F W' ⟨U.1, U.2.trans h⟩
    let := G₂_modZW π Z F W U
    change (c • x.1 ⟨U.1, U.2.trans h⟩ : (G₂ π Z F).obj U.1.1)
      = (((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE h).op).hom c • x.1 ⟨U.1, U.2.trans h⟩
    obtain ⟨ℓ, hℓ⟩ := ((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι_app_surjective U.1
      ((((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map (homOfLE (U.2.trans h)).op).hom c)
    rw [G₂_modZW_smul π Z F W' ⟨U.1, U.2.trans h⟩ c ℓ hℓ,
      G₂_modZW_smul π Z F W U _ ℓ
        (hℓ.trans (by rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl))])
  res_refl W := LinearMap.ext fun x => Subtype.ext (funext fun U => by
    change x.1 ⟨U.1, _⟩ = x.1 U; congr 1)
  res_comp h h' := LinearMap.ext fun x => Subtype.ext (funext fun U => by
    change x.1 ⟨U.1, _⟩ = x.1 ⟨U.1, _⟩; congr 1)

def annPull_eval (U : V.affineOpens) :
    (annPullPMod π Z F).obj ((subschemeInc Z) ⁻¹ᵁ U.1) →ₗ[R] (G₂ π Z F).obj U.1 where
  toFun x := x.1 ⟨U, le_rfl⟩
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

theorem preimage_le_hdisj {U U' : V.Opens} (h : (subschemeInc Z) ⁻¹ᵁ U' ≤ (subschemeInc Z) ⁻¹ᵁ U) :
    ((U' : Set V) \ U) ∩ Z = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨⟨hxU', hxU⟩, hxZ⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range (subschemeInc Z) := ((Scheme.IdealSheafData.vanishingIdeal Z)).range_subschemeι.symm ▸
    (show x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z)).support : Set V) from
      Scheme.IdealSheafData.coe_support_vanishingIdeal Z ▸ hxZ)
  exact hxU (h hxU')

theorem annPull_eval_bij [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) (U : V.affineOpens) :
    Function.Bijective (annPull_eval π Z F U) := by
  let V₀ : annPullIdx Z ((subschemeInc Z) ⁻¹ᵁ U.1) → annPullIdx Z ((subschemeInc Z) ⁻¹ᵁ U.1) :=
    fun U' => ⟨⟨U'.1.1 ⊓ U.1, Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π U'.1.2
      U.2⟩,
      (Opens.map ((subschemeInc Z)).base).monotone inf_le_right⟩
  have hbij : ∀ U', Function.Bijective
      ((G₂ π Z F).res (U := (V₀ U').1.1) (U' := U'.1.1) inf_le_left) := fun U' =>
    G₂_res_bij π Z F hFq (U := U'.1) (U' := (V₀ U').1) inf_le_left
      (by simpa only [Opens.coe_inf, Set.sdiff_self_inter, V₀]
        using preimage_le_hdisj Z U'.2)
  refine ⟨fun x y hxy => Subtype.ext (funext fun U' => (hbij U').1 ?_), fun y => ?_⟩
  · rw [x.2 (V₀ U') U' inf_le_left, y.2 (V₀ U') U' inf_le_left,
      ← x.2 (V₀ U') ⟨U, le_rfl⟩ inf_le_right, ← y.2 (V₀ U') ⟨U, le_rfl⟩ inf_le_right]
    exact congrArg _ hxy
  · let e := fun U' => Equiv.ofBijective _ (hbij U')
    have hsymm : ∀ U' w, (G₂ π Z F).res (U' := U'.1.1) inf_le_left
        ((e U').symm w) = w := fun U' w => (e U').apply_symm_apply w
    refine ⟨⟨fun U' => (e U').symm ((G₂ π Z F).res inf_le_right y),
      fun U'' U' hle => (hbij U'').1 ?_⟩, (e ⟨U, le_rfl⟩).symm_apply_eq.mpr rfl⟩
    rw [hsymm U'', ← LinearMap.comp_apply, ← (G₂ π Z F).res_comp inf_le_left hle,
      (G₂ π Z F).res_comp
        (inf_le_inf_right U.1 hle : (V₀ U'').1.1 ≤ (V₀ U').1.1) inf_le_left,
      LinearMap.comp_apply, hsymm U', ← LinearMap.comp_apply,
      ← (G₂ π Z F).res_comp]

end AnnPull

section QuotG3

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable (Z : Closeds V) (F : OModulePresheaf π)
abbrev quotAnnΓmod (U : V.Opens) :
    Module Γ(V, U) (F.obj U ⧸ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U) := by
  let p : Submodule Γ(V, U) (F.obj U) :=
    { carrier := annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U
      zero_mem' := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).zero_mem, add_mem' := fun hx hy => (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).add_mem hx hy
      smul_mem' := fun a y hy => annIdealSub_Γsmul π (Scheme.IdealSheafData.vanishingIdeal Z) F U a y hy }
  exact Submodule.Quotient.module p

theorem quotAnnΓmod_mk (U : V.Opens) (a : Γ(V, U)) (y : F.obj U) :
    letI := quotAnnΓmod π Z F U
    a • (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).mkQ y
      = (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).mkQ (a • y) :=
  rfl

def quotAnnPMod : OModulePresheaf π where
  obj U := F.obj U ⧸ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U := quotAnnΓmod π Z F U
  isScalarTower U := by
    let := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule; let := quotAnnΓmod π Z F U
    have := F.isScalarTower U
    refine ⟨fun r a x => ?_⟩
    obtain ⟨y, rfl⟩ := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).mkQ_surjective x
    rw [quotAnnΓmod_mk, quotAnnΓmod_mk, ← map_smul, smul_assoc]
  res h := Submodule.mapQ _ _ (F.res h) (fun x hx => annIdealSub_res π (Scheme.IdealSheafData.vanishingIdeal Z) F h x hx)
  res_smul {U U'} h a x := by
    let := quotAnnΓmod π Z F U'
    let := quotAnnΓmod π Z F U
    obtain ⟨y, rfl⟩ := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U').mkQ_surjective x
    rw [quotAnnΓmod_mk]
    change (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U).mkQ (F.res h (a • y)) = _
    rw [F.res_smul h a y, ← quotAnnΓmod_mk]
    rfl
  res_refl U := by
    refine LinearMap.ext fun x => Quotient.inductionOn' x fun y => ?_
    exact congrArg (Submodule.Quotient.mk) (LinearMap.congr_fun (F.res_refl U) y)
  res_comp h h' := by
    refine LinearMap.ext fun x => Quotient.inductionOn' x fun y => ?_
    exact congrArg (Submodule.Quotient.mk) (LinearMap.congr_fun (F.res_comp h h') y)

def devSES [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.AffSES
      (OModulePresheaf.pushforward π (subschemeInc Z) (annPullPMod π Z F))
      F (quotAnnPMod π Z F) where
  inc :=
    { app := fun U => (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).subtype
        ∘ₗ annPull_eval π Z F U
      app_smul := fun U a x => by
        have key := G₂_modZW_smul π Z F (subschemeInc Z ⁻¹ᵁ U.1) ⟨U, le_rfl⟩
          ((((Scheme.IdealSheafData.vanishingIdeal Z)).subschemeι.appLE U.1 _ le_rfl).hom a) a
          (by rw [← Scheme.Hom.app_eq_appLE,
                show (homOfLE (le_rfl : _ ≤ subschemeInc Z ⁻¹ᵁ U.1)).op = 𝟙 _ from rfl,
                ((Scheme.IdealSheafData.vanishingIdeal Z)).subscheme.presheaf.map_id]; rfl)
          (x.1 ⟨U, le_rfl⟩)
        exact congrArg Subtype.val key
      naturality := fun {U U'} h => LinearMap.ext fun x =>
        (congrArg Subtype.val (x.2 ⟨U, (Opens.map (subschemeInc Z).base).monotone h⟩
          ⟨U', le_rfl⟩ h)).symm }
  proj :=
    { app := fun U => (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ
      app_smul := fun U a x => (quotAnnΓmod_mk π Z F U.1 a x).symm
      naturality := fun {U U'} h => rfl }
  injective := fun U => Subtype.val_injective.comp (annPull_eval_bij π Z F hFq U).1
  surjective := fun U => Submodule.mkQ_surjective _
  exact := fun U => le_antisymm
    (LinearMap.range_le_ker_iff.mpr (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).mpr (x.1 ⟨U, le_rfl⟩).2))
    (fun y hy => by
      obtain ⟨x, hx⟩ := (annPull_eval_bij π Z F hFq U).2
        ⟨y, (Submodule.Quotient.mk_eq_zero _).mp hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩)

theorem annPull_eval_Γsmul [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) (U : V.affineOpens) (a : Γ(V, U.1))
    (x : (OModulePresheaf.pushforward π (subschemeInc Z)
      (annPullPMod π Z F)).obj U.1) :
    annPull_eval π Z F U (a • x) = a • annPull_eval π Z F U x :=
  Subtype.val_injective ((devSES π Z F hFq).inc.app_smul U a x)

theorem annPull_eval_nat {U U' : V.affineOpens} (h : U.1 ≤ U'.1)
    (x : (OModulePresheaf.pushforward π (subschemeInc Z)
      (annPullPMod π Z F)).obj U'.1) :
    annPull_eval π Z F U
        ((OModulePresheaf.pushforward π (subschemeInc Z)
          (annPullPMod π Z F)).res h x)
      = (annIdealPMod π (Scheme.IdealSheafData.vanishingIdeal Z) F).res h (annPull_eval π Z F U' x) :=
  (x.2 ⟨U, (Opens.map (subschemeInc Z).base).monotone h⟩ ⟨U', le_rfl⟩ h).symm

theorem closedPushAnnPull_isCoherent [IsSeparated π] [IsLocallyNoetherian V]
    (hFc : OModulePresheaf.IsCoherent F) (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsCoherent (OModulePresheaf.pushforward π (subschemeInc Z)
      (annPullPMod π Z F)) := fun U => by
  have := IsLocallyNoetherian.component_noetherian U; have := hFc U
  exact Module.Finite.of_injective
    ({ toFun := (devSES π Z F hFq).inc.app U, map_add' := map_add _
       map_smul' := (devSES π Z F hFq).inc.app_smul U } : _ →ₗ[Γ(V, U.1)] F.obj U.1)
    ((devSES π Z F hFq).injective U)

theorem closedPushAnnPull_isQCF [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (OModulePresheaf.pushforward π (subschemeInc Z)
      (annPullPMod π Z F)) := fun U f => by
  have hbijU := annPull_eval_bij π Z F hFq U
  have hbijD := annPull_eval_bij π Z F hFq (V.affineBasicOpen f)
  have hnat := annPull_eval_nat π Z F (U := V.affineBasicOpen f) (U' := U)
    (V.basicOpen_le f)
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, z, hz⟩ := (annIdealPMod_isQCF π (Scheme.IdealSheafData.vanishingIdeal Z) F hFq U f).1
      (annPull_eval π Z F (V.affineBasicOpen f) x)
    obtain ⟨y, hy⟩ := hbijU.2 z
    exact ⟨n, y, hbijD.1 <| (hnat y).trans <| (congrArg _ hy).trans <| hz.trans
      (annPull_eval_Γsmul π Z F hFq (V.affineBasicOpen f) _ x).symm⟩
  · obtain ⟨n, hn⟩ := (annIdealPMod_isQCF π (Scheme.IdealSheafData.vanishingIdeal Z) F hFq U f).2
      (annPull_eval π Z F U y)
      ((hnat y).symm.trans <| (congrArg _ hy).trans
        (annPull_eval π Z F (V.affineBasicOpen f)).map_zero)
    exact ⟨n, hbijU.1 <| (annPull_eval_Γsmul π Z F hFq U _ y).trans <|
      hn.trans (annPull_eval π Z F U).map_zero.symm⟩

theorem closedPushAnnPull_suppIn [IsSeparated π] [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.SupportedIn (OModulePresheaf.pushforward π (subschemeInc Z)
      (annPullPMod π Z F)) Z := fun U hU => by
  have := annIdealPMod_suppIn π Z F U hU
  exact (annPull_eval_bij π Z F hFq U).1.subsingleton

theorem quotAnnPMod_isCoherent [IsLocallyNoetherian V]
    (hFc : OModulePresheaf.IsCoherent F) :
    OModulePresheaf.IsCoherent (quotAnnPMod π Z F) := fun U => by
  let : Module Γ(V, U.1) (F.obj U.1 ⧸ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1) :=
    quotAnnΓmod π Z F U.1
  have : Module.Finite Γ(V, U.1) (F.obj U.1) := hFc U
  change Module.Finite Γ(V, U.1) (F.obj U.1 ⧸ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1)
  let mkΓ : F.obj U.1 →ₗ[Γ(V, U.1)] (F.obj U.1 ⧸ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1) :=
    { toFun := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ
      map_add' := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ.map_add
      map_smul' := fun a y => (quotAnnΓmod_mk π Z F U.1 a y).symm }
  exact Module.Finite.of_surjective mkΓ (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ_surjective

theorem quotAnnPMod_isQCF [IsLocallyNoetherian V]
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (quotAnnPMod π Z F) := fun U f => by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  have := IsLocallyNoetherian.component_noetherian U
  set Df : V.affineOpens := ⟨V.basicOpen f, U.2.basicOpen f⟩
  let ρ := (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨x', rfl⟩ := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F Df.1).mkQ_surjective x
    obtain ⟨n, z, hz⟩ := (hFq U f).1 x'
    exact ⟨n, (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ z,
      (congrArg _ hz).trans (quotAnnΓmod_mk π Z F Df.1 _ x').symm⟩
  · obtain ⟨y', rfl⟩ := (annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1).mkQ_surjective y
    have hy' : F.res (V.basicOpen_le f) y' ∈ annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F Df.1 :=
      (Submodule.Quotient.mk_eq_zero _).mp hy
    have hres0 : ∀ a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U, F.res (V.basicOpen_le f) (a • y') = 0 := fun a ha => by
      have hρa : ρ a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z)).ideal Df :=
        ((Scheme.IdealSheafData.vanishingIdeal Z)).map_ideal (U := Df) (V := U) (V.basicOpen_le f) ▸ Ideal.mem_map_of_mem ρ ha
      rw [F.res_smul]
      exact (annIdealSub_affine π (Scheme.IdealSheafData.vanishingIdeal Z) F Df _).mp hy' (ρ a) hρa
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U) : (((Scheme.IdealSheafData.vanishingIdeal Z)).ideal U).FG)
    choose Ma hMa using fun a : s =>
      (hFq U f).2 (a.1 • y') (hres0 a.1 (hs ▸ Ideal.subset_span a.2))
    refine ⟨s.attach.sup Ma, (Submodule.Quotient.mk_eq_zero _).mpr
      ((annIdealSub_affine π (Scheme.IdealSheafData.vanishingIdeal Z) F U (f ^ s.attach.sup Ma • y')).mpr
        fun a ha => ?_)⟩
    rw [← hs] at ha
    refine Submodule.span_induction (fun b hb => ?_) (by rw [zero_smul])
      (fun b₁ b₂ _ _ h₁ h₂ => by rw [add_smul, h₁, h₂, add_zero])
      (fun d b _ hb => by rw [smul_eq_mul, mul_smul, hb, smul_zero]) ha
    have hle : Ma ⟨b, hb⟩ ≤ s.attach.sup Ma := Finset.le_sup (Finset.mem_attach s ⟨b, hb⟩)
    rw [smul_comm, ← Nat.sub_add_cancel hle, pow_add, mul_smul, hMa ⟨b, hb⟩, smul_zero]

theorem quotAnnPMod_subsingleton (U : V.affineOpens)
    (hAnn : ∀ a ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U, ∀ x : F.obj U.1, a • x = 0) :
    Subsingleton ((quotAnnPMod π Z F).obj U.1) := by
  have htop : annIdealSub π (Scheme.IdealSheafData.vanishingIdeal Z) F U.1 = ⊤ := top_unique fun x _ =>
    (annIdealSub_affine π (Scheme.IdealSheafData.vanishingIdeal Z) F U x).mpr fun a ha => hAnn a ha x
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.eq _).mpr (htop ▸ Submodule.mem_top)⟩

end QuotG3

theorem devStep'_exists {R : Type u} [CommRing R] [IsNoetherianRing R]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π] [IsNoetherian V]
    (F : OModulePresheaf π) (hFc : OModulePresheaf.IsCoherent F)
    (hFq : OModulePresheaf.IsQuasicoherent F) (Y : Closeds V)
    (hYne : (Y : Set V).Nonempty) (_hFs : OModulePresheaf.SupportedIn F Y)
    (hAnn : ∀ U : V.affineOpens, ∀ a ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U,
      ∀ x : F.obj U.1, a • x = 0) :
    Nonempty (OModulePresheaf.DevissageStep F Y) := by
  obtain ⟨S, hSirr, hSeq⟩ := NoetherianSpace.exists_finset_irreducible Y
  have hSne : S.Nonempty := Finset.nonempty_of_ne_empty fun hS => hYne.ne_empty
    (congrArg SetLike.coe (hSeq.trans (hS ▸ Finset.sup_empty)))
  obtain ⟨Z₀, hZ₀S, hZ₀max⟩ := S.exists_maximal hSne
  have hZ₀irr : IsIrreducible (Z₀ : Set V) := hSirr ⟨Z₀, hZ₀S⟩
  have hZ₀le : Z₀ ≤ Y := hSeq ▸ Finset.le_sup (f := id) hZ₀S
  let Z₁ : Closeds V := ⟨closure ((Y : Set V) \ Z₀), isClosed_closure⟩
  have hZ₁le : Z₁ ≤ Y := Y.2.closure_subset_iff.mpr Set.sdiff_subset
  have hZ₀not : ¬ (Z₀ : Set V) ⊆ Z₁ := fun hZ₀Z₁ => by
    classical
    have hcov : (Y : Set V) \ Z₀ ⊆ ↑((S.erase Z₀).sup id) := fun y ⟨hyY, hyZ₀⟩ => by
      have : y ∈ (↑(S.sup id) : Set V) := hSeq ▸ hyY
      simp only [Closeds.coe_finset_sup, id, Function.comp_def, Finset.sup_set_eq_biUnion,
        Set.mem_iUnion, exists_prop] at this ⊢
      obtain ⟨Z', hZ'S, hyZ'⟩ := this
      exact ⟨Z', Finset.mem_erase.mpr ⟨fun h => hyZ₀ (h ▸ hyZ'), hZ'S⟩, hyZ'⟩
    have hZ₀cov : (Z₀ : Set V) ⊆ ↑((S.erase Z₀).sup id) :=
      hZ₀Z₁.trans (((S.erase Z₀).sup id).2.closure_subset_iff.mpr hcov)
    have hsU : (↑((S.erase Z₀).sup id) : Set V)
        = ⋃₀ ↑((S.erase Z₀).image (SetLike.coe : Closeds V → Set V)) := by
      simp [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.sUnion_image, and_comm]
    obtain ⟨t, htT, hZ₀t⟩ := (isIrreducible_iff_sUnion_isClosed.mp hZ₀irr)
      ((S.erase Z₀).image SetLike.coe)
      (fun z hz => by obtain ⟨Z', _, rfl⟩ := Finset.mem_image.mp hz; exact Z'.2)
      (hsU ▸ hZ₀cov)
    obtain ⟨Z', hZ'e, rfl⟩ := Finset.mem_image.mp htT
    exact (Finset.mem_erase.mp hZ'e).1
      (le_antisymm (hZ₀max (Finset.mem_of_mem_erase hZ'e) hZ₀t) hZ₀t)
  refine ⟨{
    Z₀ := Z₀
    isIntegral := Scheme.isIntegral_subscheme_vanishingIdeal Z₀ hZ₀irr
    Z₀_le := hZ₀le
    Z₀_nonempty := hZ₀irr.nonempty
    H := annPullPMod π Z₀ F
    isCoherent_pushforward := closedPushAnnPull_isCoherent π Z₀ F hFc hFq
    isQuasicoherent_pushforward := closedPushAnnPull_isQCF π Z₀ F hFq
    supportedIn_pushforward := closedPushAnnPull_suppIn π Z₀ F hFq
    G₃ := quotAnnPMod π Z₀ F
    ses := devSES π Z₀ F hFq
    Z₁ := Z₁
    Z₁_lt := lt_of_le_of_ne hZ₁le fun hYZ₁ => hZ₀not (hYZ₁ ▸ hZ₀le)
    isCoherent_G₃ := quotAnnPMod_isCoherent π Z₀ F hFc
    isQuasicoherent_G₃ := quotAnnPMod_isQCF π Z₀ F hFq
    supportedIn_G₃ := fun U hU => quotAnnPMod_subsingleton π Z₀ F U fun a ha x => ?_ }⟩
  have hUY : ((U : V.Opens) : Set V) ∩ Y = ((U : V.Opens) : Set V) ∩ Z₀ :=
    le_antisymm (fun y ⟨hyU, hyY⟩ => ⟨hyU, by_contra fun hyZ₀ =>
        Set.eq_empty_iff_forall_notMem.mp hU y ⟨hyU, subset_closure ⟨hyY, hyZ₀⟩⟩⟩)
      (Set.inter_subset_inter_right _ hZ₀le)
  have hIeq : (Scheme.IdealSheafData.vanishingIdeal Z₀).ideal U
      = (Scheme.IdealSheafData.vanishingIdeal Y).ideal U := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    congr 1; ext p; constructor <;> intro hp
    · exact (hUY ▸ ⟨U.2.range_fromSpec ▸ Set.mem_range_self p, Set.mem_preimage.mp hp⟩
        : _ ∈ ((U : V.Opens) : Set V) ∩ Y).2
    · exact (hUY ▸ ⟨U.2.range_fromSpec ▸ Set.mem_range_self p, Set.mem_preimage.mp hp⟩
        : _ ∈ ((U : V.Opens) : Set V) ∩ Z₀).2
  exact hAnn U a (hIeq ▸ ha) x

theorem hasDevissageStep : OModulePresheaf.HasDevissageStep.{u} := by
  intro R _ _ V π _ _ F hFc hFq Y hYne hFs hAnn
  exact devStep'_exists π F hFc hFq Y hYne hFs hAnn

end AlgebraicGeometry.OModulePresheaf.G5B

end

universe u

end AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_hasDevissageStep
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_hasDevissageStep AlgebraicGeometry CategoryTheory TopologicalSpace Opposite in
theorem AlgebraicGeometry.OModulePresheaf.hasDevissageStep :
    AlgebraicGeometry.OModulePresheaf.HasDevissageStep.{u} :=
  AlgebraicGeometry.OModulePresheaf.G5B.hasDevissageStep

end Src_DotTwoNeronPort215
