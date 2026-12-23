import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.Tactic.NormNum
import Mathlib.Util.WithWeakNamespace

section Src_DotTwoChevalleyPort013

section

namespace AbelianVarieties
namespace NOSProofs
namespace FiniteGaloisDescent
universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace GaloisDescent

section Twist

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (fX : X ⟶ Spec
    (CommRingCat.of k))

noncomputable abbrev gK (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

theorem specMap_algEquiv_comp_gK (σ : K ≃ₐ[k] K) :
    Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) ≫ gK k K = gK k K := by
  rw [gK, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact (σ : K →ₐ[k] K).commutes a

noncomputable def galTwist (σ : K ≃ₐ[k] K) :
    pullback fX (gK k K) ⟶ pullback fX (gK k K) :=
  pullback.map fX (gK k K) fX (gK k K) (𝟙 X) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+*
      K))) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id,
        specMap_algEquiv_comp_gK])

@[local simp] theorem galTwist_fst (σ : K ≃ₐ[k] K) : galTwist fX σ ≫ pullback.fst fX (gK k K) =
    pullback.fst fX (gK k K) := by
  rw [galTwist, pullback.lift_fst, Category.comp_id]

@[local simp] theorem galTwist_snd (σ : K ≃ₐ[k] K) :
    galTwist fX σ ≫ pullback.snd fX (gK k K) =
      pullback.snd fX (gK k K) ≫ Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) := by
  rw [galTwist, pullback.lift_snd]

theorem pullback_map_eq_galTwist (σ : K ≃ₐ[k] K)
    (h₁ : fX ≫ 𝟙 (Spec (CommRingCat.of k)) = 𝟙 X ≫ fX)
    (h₂ : gK k K ≫ 𝟙 (Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) ≫ gK k K) :
    pullback.map fX (gK k K) fX (gK k K) (𝟙 X) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K
        →+* K))) (𝟙 _) h₁ h₂ =
      galTwist fX σ := rfl

end Twist

section KernelPair

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (fX : X ⟶ Spec
    (CommRingCat.of k))

section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

noncomputable def tensorSelfToPi : K ⊗[k] K →ₐ[K] ((K ≃ₐ[k] K) → K) :=
  Algebra.TensorProduct.lift (Algebra.ofId K ((K ≃ₐ[k] K) → K))
    (AlgHom.pi (R := k) (fun σ : K ≃ₐ[k] K => (σ : K →ₐ[k] K))) (fun _ _ =>
        Commute.all _ _)

@[local simp] theorem tensorSelfToPi_tmul (a b : K) :
    tensorSelfToPi k K (a ⊗ₜ[k] b) = fun σ => a * σ b := by
  rw [tensorSelfToPi, Algebra.TensorProduct.lift_tmul]
  funext σ
  rfl

variable [FiniteDimensional k K] [IsGalois k K]

omit [IsGalois k K] in
theorem tensorSelfToPi_surjective : Function.Surjective (tensorSelfToPi k K) := by
  classical
  let e := Module.Free.chooseBasis k K
  have hq : Submodule.span K (Set.range fun i (σ : K ≃ₐ[k] K) => σ (e i)) = ⊤ := by
    apply span_flip_eq_top_iff_linearIndependent.mpr <|
      ((linearIndependent_algHom_toLinearMap k K K).comp _
        (algEquivEquivAlgHom k K).injective).map' _ (e.constr K).symm.ker
  have hle : Submodule.span K (Set.range fun i (σ : K ≃ₐ[k] K) => σ (e i)) ≤
      LinearMap.range (tensorSelfToPi k K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : K) ⊗ₜ[k] e i, ?_⟩
    rw [AlgHom.toLinearMap_apply, tensorSelfToPi_tmul]
    funext σ
    rw [one_mul]
  intro v
  have hv : v ∈ LinearMap.range (tensorSelfToPi k K).toLinearMap := hle (hq ▸ Submodule.mem_top)
  obtain ⟨z, hz⟩ := hv
  exact ⟨z, hz⟩

theorem tensorSelfToPi_bijective : Function.Bijective (tensorSelfToPi k K) := by
  classical
  let e := Module.Free.chooseBasis k K
  let bT := Algebra.TensorProduct.basis K e
  have : FiniteDimensional K (K ⊗[k] K) := Module.Finite.of_basis bT
  have hdim : Module.finrank K (K ⊗[k] K) = Module.finrank K ((K ≃ₐ[k] K) → K) := by
    rw [Module.finrank_eq_card_basis bT, Module.finrank_fintype_fun_eq_card, ←
        Module.finrank_eq_card_basis e,
      Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
  refine ⟨?_, tensorSelfToPi_surjective k K⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := (tensorSelfToPi k
      K).toLinearMap)).mpr
    (tensorSelfToPi_surjective k K)

noncomputable def tensorSelfAlgEquivPi
    (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] :
    K ⊗[k] K ≃ₐ[K] ((K ≃ₐ[k] K) → K) :=
  AlgEquiv.ofBijective (tensorSelfToPi k K) (tensorSelfToPi_bijective k K)

@[local simp] theorem tensorSelfAlgEquivPi_tmul
    (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] (a b :
        K) :
    tensorSelfAlgEquivPi k K (a ⊗ₜ[k] b) = fun σ => a * σ b := by
  rw [tensorSelfAlgEquivPi, AlgEquiv.ofBijective_apply, tensorSelfToPi_tmul]

end

noncomputable def kpInj (σ : K ≃ₐ[k] K) :
    pullback fX (gK k K) ⟶ pullback (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K)) :=
  pullback.lift (𝟙 _) (galTwist fX σ) (by rw [Category.id_comp, galTwist_fst])

@[local simp] theorem kpInj_fst (σ : K ≃ₐ[k] K) : kpInj fX σ ≫ pullback.fst _ _ = 𝟙 _ :=
    pullback.lift_fst _ _ _
@[local simp] theorem kpInj_snd (σ : K ≃ₐ[k] K) : kpInj fX σ ≫ pullback.snd _ _ = galTwist fX σ :=
    pullback.lift_snd _ _ _

noncomputable def rho [FiniteDimensional k K] [IsGalois k K] (σ : K ≃ₐ[k] K) : K ⊗[k] K →+* K :=
  (Pi.evalRingHom (fun _ : K ≃ₐ[k] K => K) σ).comp (tensorSelfAlgEquivPi k K).toRingEquiv.toRingHom

theorem rho_comp_includeLeft [FiniteDimensional k K] [IsGalois k K] (σ : K ≃ₐ[k] K) :
    (rho (k := k) (K := K) σ).comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id K := by
  ext a
  change (tensorSelfAlgEquivPi k K (a ⊗ₜ[k] (1 : K))) σ = a
  simp only [tensorSelfAlgEquivPi_tmul, map_one, mul_one]

theorem rho_comp_includeRight [FiniteDimensional k K] [IsGalois k K] (σ : K ≃ₐ[k] K) :
    (rho (k := k) (K := K) σ).comp (Algebra.TensorProduct.includeRight (R := k) (A := K) (B :=
        K)).toRingHom =
      ((σ : K →ₐ[k] K) : K →+* K) := by
  ext b
  change (tensorSelfAlgEquivPi k K ((1 : K) ⊗ₜ[k] b)) σ = σ b
  simp only [tensorSelfAlgEquivPi_tmul, one_mul]

noncomputable def specTensorCover [FiniteDimensional k K] [IsGalois k K] :
    (Spec (CommRingCat.of (K ⊗[k] K))).OpenCover :=
  Scheme.Cover.mkOfCovers (K ≃ₐ[k] K) (fun _ => Spec (CommRingCat.of K))
    (fun σ => Spec.map (CommRingCat.ofHom (rho (k := k) (K := K) σ)))
    (by
      intro x
      obtain ⟨σ, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
        (PrimeSpectrum.comap (tensorSelfAlgEquivPi k K).symm.toRingEquiv.toRingHom x)
      refine ⟨σ, q, ?_⟩
      change PrimeSpectrum.comap (tensorSelfAlgEquivPi k K).toRingEquiv.toRingHom
        (PrimeSpectrum.comap (Pi.evalRingHom (fun _ : K ≃ₐ[k] K => K) σ) q) = x
      rw [hq]
      apply PrimeSpectrum.ext
      ext b
      change (tensorSelfAlgEquivPi k K).symm.toRingEquiv.toRingHom ((tensorSelfAlgEquivPi k
          K).toRingEquiv.toRingHom b) ∈ x.asIdeal ↔
        b ∈ x.asIdeal
      rw [show (tensorSelfAlgEquivPi k K).symm.toRingEquiv.toRingHom ((tensorSelfAlgEquivPi k
          K).toRingEquiv.toRingHom b) = b from
        (tensorSelfAlgEquivPi k K).symm_apply_apply b])
    (by
      intro σ
      change IsOpenImmersion (Spec.map (CommRingCat.ofHom ((Pi.evalRingHom (fun _ : K ≃ₐ[k] K => K)
          σ).comp
        (tensorSelfAlgEquivPi k K).toRingEquiv.toRingHom)))
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      have : IsIso (Spec.map (CommRingCat.ofHom (tensorSelfAlgEquivPi k K).toRingEquiv.toRingHom))
          :=
        inferInstanceAs (IsIso (Spec.map (tensorSelfAlgEquivPi k
            K).toRingEquiv.toCommRingCatIso.hom))
      infer_instance)

theorem hom_ext_kernelPair [FiniteDimensional k K] [IsGalois k K] {W : Scheme.{u}}
    (u₁ u₂ : pullback (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K)) ⟶ W)
    (h : ∀ σ : K ≃ₐ[k] K, kpInj fX σ ≫ u₁ = kpInj fX σ ≫ u₂) : u₁ = u₂ := by
  have hcond : ((pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫
      (pullback.snd fX (gK k K))) ≫ gK k K = ((pullback.snd (pullback.fst fX (gK k K))
      (pullback.fst fX (gK k K))) ≫ (pullback.snd fX (gK k K))) ≫ gK k K := by
    simp only [Category.assoc]
    rw [← pullback.condition (f := fX) (g := gK k K)]
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  let ψ : pullback (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K)) ⟶ Spec (CommRingCat.of (K
      ⊗[k] K)) :=
    pullback.lift ((pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫
        (pullback.snd fX (gK k K))) ((pullback.snd (pullback.fst fX (gK k K)) (pullback.fst fX (gK
        k K))) ≫ (pullback.snd fX (gK k K))) hcond ≫ (pullbackSpecIso k K K).hom
  have hψL : ψ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      (pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫ (pullback.snd fX (gK k
      K)) := by
    simp only [ψ, Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  have hψR : ψ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := K)
      (B := K)).toRingHom) =
      (pullback.snd (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫ (pullback.snd fX (gK k
          K)) := by
    simp only [ψ, Category.assoc]
    erw [pullbackSpecIso_hom_snd]
    rw [pullback.lift_snd]
  let 𝒱 := (specTensorCover (k := k) (K := K)).pullback₁ ψ
  refine Scheme.Cover.hom_ext 𝒱 u₁ u₂ fun (σ : K ≃ₐ[k] K) => ?_
  have hV : 𝒱.f σ ≫ ψ = pullback.snd ψ _ ≫ Spec.map (CommRingCat.ofHom (rho (k := k) (K := K) σ))
      := by
    exact pullback.condition
  have key : 𝒱.f σ ≫ (pullback.snd (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) = (𝒱.f σ
      ≫ (pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K)))) ≫ galTwist fX σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, galTwist_fst]
      change 𝒱.f σ ≫ (pullback.snd (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫
          pullback.fst fX (gK k K) = 𝒱.f σ ≫ (pullback.fst (pullback.fst fX (gK k K)) (pullback.fst
          fX (gK k K))) ≫ pullback.fst fX (gK k K)
      rw [pullback.condition]
    · rw [Category.assoc, Category.assoc, galTwist_snd]
      have hV' : ∀ {Z : Scheme.{u}} (g : Spec (CommRingCat.of (K ⊗[k] K)) ⟶ Z),
          𝒱.f σ ≫ ψ ≫ g = pullback.snd ψ (specTensorCover.f σ) ≫ (Spec.map (CommRingCat.ofHom (rho
              (k := k) (K := K) σ)) ≫ g) := by
        intro Z g
        have := congrArg (· ≫ g) hV
        simp only [Category.assoc] at this
        exact this
      have eL : 𝒱.f σ ≫ (pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫
          (pullback.snd fX (gK k K)) = pullback.snd ψ (specTensorCover.f σ) := by
        rw [← hψL, hV']
        erw [← Spec.map_comp]
        rw [← CommRingCat.ofHom_comp, rho_comp_includeLeft, CommRingCat.ofHom_id, Spec.map_id]
        exact Category.comp_id _
      have eR : 𝒱.f σ ≫ (pullback.snd (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K))) ≫
          (pullback.snd fX (gK k K)) = pullback.snd ψ (specTensorCover.f σ) ≫ Spec.map
          (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) := by
        rw [← hψR, hV']
        erw [← Spec.map_comp]
        rw [← CommRingCat.ofHom_comp, rho_comp_includeRight]
      rw [eR, ← eL]
      erw [Category.assoc, Category.assoc]
  have hfac : 𝒱.f σ = (𝒱.f σ ≫ (pullback.fst (pullback.fst fX (gK k K)) (pullback.fst fX (gK k
      K)))) ≫ kpInj fX σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, kpInj_fst, Category.comp_id]
    · rw [Category.assoc, kpInj_snd]; exact key
  rw [hfac]
  simp only [Category.assoc, h σ]

end KernelPair

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))

theorem exists_eq_pullback_map
    (f : pullback fX (gK k K) ⟶ pullback fY (gK k K))
    (hf : f ≫ pullback.snd fY (gK k K) = pullback.snd fX (gK k K))
    (hgal : ∀ σ : K ≃ₐ[k] K, galTwist fX σ ≫ f = f ≫ galTwist fY σ) :
    ∃ g : X ⟶ Y, ∃ hg : g ≫ fY = fX,
      f = pullback.map fX (gK k K) fY (gK k K) g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg])
            (by rw [Category.comp_id, Category.id_comp]) := by
  have : QuasiCompact (gK k K) := inferInstance
  have : Flat (gK k K) := inferInstance
  have : Surjective (gK k K) := inferInstance
  have : QuasiCompact (pullback.fst fX (gK k K)) := inferInstance
  have : Flat (pullback.fst fX (gK k K)) := inferInstance
  have : Surjective (pullback.fst fX (gK k K)) := inferInstance
  have : EffectiveEpi (pullback.fst fX (gK k K)) := inferInstance
  let e : pullback fX (gK k K) ⟶ Y := f ≫ pullback.fst fY (gK k K)
  have hcoeq : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ pullback fX (gK k K)),
      g₁ ≫ pullback.fst fX (gK k K) = g₂ ≫ pullback.fst fX (gK k K) → g₁ ≫ e = g₂ ≫ e := by
    intro Z g₁ g₂ h12
    let z : Z ⟶ pullback (pullback.fst fX (gK k K)) (pullback.fst fX (gK k K)) := pullback.lift g₁
        g₂ h12
    have h1 : g₁ = z ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
    have h2 : g₂ = z ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
    rw [h1, h2, Category.assoc, Category.assoc]
    congr 1
    apply hom_ext_kernelPair fX
    intro σ
    rw [← Category.assoc, kpInj_fst, Category.id_comp, ← Category.assoc, kpInj_snd]
    change e = galTwist fX σ ≫ f ≫ pullback.fst fY (gK k K)
    rw [← Category.assoc, hgal σ, Category.assoc, galTwist_fst]
  let g : X ⟶ Y := EffectiveEpi.desc (pullback.fst fX (gK k K)) e (fun g₁ g₂ h => hcoeq g₁ g₂ h)
  have hfac : pullback.fst fX (gK k K) ≫ g = e := EffectiveEpi.fac _ e _
  have hg : g ≫ fY = fX := by
    rw [← cancel_epi (pullback.fst fX (gK k K)), ← Category.assoc, hfac]
    change (f ≫ pullback.fst fY (gK k K)) ≫ fY = pullback.fst fX (gK k K) ≫ fX
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf, pullback.condition]
  refine ⟨g, hg, ?_⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst, hfac]
  · rw [pullback.lift_snd, Category.comp_id, hf]

end Descent

theorem isSchemeTheoreticallyDominant_specMap_of_injective
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) := by
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine]
  have hinj : Function.Injective (Spec.map (CommRingCat.ofHom φ)).appTop.hom := by
    have e : (Spec.map (CommRingCat.ofHom φ)).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso
            (CommRingCat.of S)).inv := by
      rw [← Iso.inv_comp_eq]
      exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
    have i1 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv).1
    have i2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).1
    rw [e, CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        RingHom.coe_comp]
    exact (i1.comp hφ).comp i2
  rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ideal_bot, Ideal.map_bot, Pi.bot_apply]

theorem eq_of_pullback_fst_comp_eq
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
        [IsSeparated fY]
    (g₁ g₂ : X ⟶ Y)
    (H : pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ g₁ =
      pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ g₂) : g₁ = g₂ := by
  have : IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    isSchemeTheoreticallyDominant_specMap_of_injective
      (algebraMap k K) (algebraMap k K).injective
  have : IsSchemeTheoreticallyDominant (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k
      K)))) :=
    inferInstance
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from fY]
    infer_instance
  let e := equalizer.ι g₁ g₂
  have : IsClosedImmersion e := inferInstance
  let l := equalizer.lift _ H
  have hl : l ≫ e = pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
      equalizer.lift_ι _ _
  have hker : e.ker = ⊥ := by
    apply le_bot_iff.mp
    have := Scheme.Hom.le_ker_comp l e
    rw [hl, Scheme.Hom.ker_eq_bot (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k
        K))))] at this
    exact this
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  exact eq_of_epi_equalizer

end GaloisDescent

end FiniteGaloisDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FiniteGaloisDescent
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
open GaloisDescent in
theorem AlgebraicGeometry.exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq_of_finiteDimensional
    (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (X Y : Scheme.{u}) (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fY] [LocallyOfFiniteType fY]
    (f : pullback fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ pullback fY (Spec.map
        (CommRingCat.ofHom (algebraMap k K))))
    (hf : f ≫ pullback.snd fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hgal : ∀ (σ : K ≃ₐ[k] K)
      (hσ : Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom (algebraMap k K))),
      pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fX (Spec.map
          (CommRingCat.ofHom (algebraMap k K)))
          (𝟙 X) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K))) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ f =
        f ≫ pullback.map fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
            (CommRingCat.ofHom (algebraMap k K)))
          (𝟙 Y) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K))) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ])) :
    ∃ g : X ⟶ Y, ∃ hg : g ≫ fY = fX,
      f = pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
          (CommRingCat.ofHom (algebraMap k K)))
            g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg]) (by rw [Category.comp_id,
                Category.id_comp]) ∧
      ∀ (g' : X ⟶ Y) (hg' : g' ≫ fY = fX),
        f = pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
            (CommRingCat.ofHom (algebraMap k K)))
              g' (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg']) (by rw [Category.comp_id,
                  Category.id_comp]) →
        g' = g := by
  have hgal' : ∀ σ : K ≃ₐ[k] K, galTwist fX σ ≫ f = f ≫ galTwist fY σ := by
    intro σ
    have := hgal σ (specMap_algEquiv_comp_gK σ)
    rw [pullback_map_eq_galTwist, pullback_map_eq_galTwist] at this
    exact this
  obtain ⟨g, hg, hfg⟩ := exists_eq_pullback_map fX fY f hf hgal'
  refine ⟨g, hg, hfg, ?_⟩
  intro g' hg' hfg'
  exact eq_of_pullback_fst_comp_eq fX fY g' g (K := K) (by
    have := congrArg (· ≫ pullback.fst fY (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (hfg'.symm.trans hfg)
    simpa only [pullback.lift_fst] using this)
end
end

end Src_DotTwoChevalleyPort013

section Src_DotTwoGroupLikePort02

section

namespace AbelianVarieties.NOSProofs.Reduction_Support_HopfAlgebra_AntipodeAntipode

open Coalgebra
open HopfAlgebra
open scoped TensorProduct
open scoped Coalgebra.TensorProduct

namespace HopfAlgebra

section GeneralHopf
variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [HopfAlgebra R A]

private theorem antipode_algebraMap' (r : R) :
    antipode R (algebraMap R A r) = algebraMap R A r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

private theorem toConv_antipode_mul_toConv_id' :
    WithConv.toConv (antipode R (A := A)) * WithConv.toConv (LinearMap.id : A →ₗ[R] A)
      = (1 : WithConv (A →ₗ[R] A)) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply, Algebra.linearMap_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_coe, id_eq]
  exact sum_antipode_mul_eq_algebraMap_counit (ℛ R a)

end GeneralHopf

section CommutativeHopf
variable {R : Type*} [CommSemiring R] {A : Type*} [CommSemiring A] [HopfAlgebra R A]

private theorem sum_antipode_antipode_mul_antipode' {a : A} {ι𝓡 : Type*}
    (𝓡 : Coalgebra.Repr R a ι𝓡) :
    ∑ i ∈ 𝓡.index, antipode R (antipode R (𝓡.left i)) * antipode R (𝓡.right i)
      = algebraMap R A (counit (R := R) a) := by
  calc ∑ i ∈ 𝓡.index, antipode R (antipode R (𝓡.left i)) * antipode R (𝓡.right i)
      = ∑ i ∈ 𝓡.index, antipode R (antipode R (𝓡.left i) * 𝓡.right i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [antipode_mul_antidistrib (antipode R (𝓡.left i)) (𝓡.right i)]
        exact mul_comm _ _
    _ = antipode R (∑ i ∈ 𝓡.index, antipode R (𝓡.left i) * 𝓡.right i) := by
        rw [map_sum]
    _ = antipode R (algebraMap R A (counit (R := R) a)) := by
        rw [sum_antipode_mul_eq_algebraMap_counit 𝓡]
    _ = algebraMap R A (counit (R := R) a) := antipode_algebraMap' _

private theorem toConv_antipode_comp_antipode_mul_toConv_antipode' :
    WithConv.toConv (antipode R ∘ₗ antipode R : A →ₗ[R] A)
        * WithConv.toConv (antipode R (A := A))
      = (1 : WithConv (A →ₗ[R] A)) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply, Algebra.linearMap_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply]
  exact sum_antipode_antipode_mul_antipode' (ℛ R a)

private theorem antipode_comp_antipode' :
    (antipode R ∘ₗ antipode R : A →ₗ[R] A) = LinearMap.id :=
  WithConv.toConv_injective
    (left_inv_eq_right_inv toConv_antipode_comp_antipode_mul_toConv_antipode'
      toConv_antipode_mul_toConv_id')

end CommutativeHopf
end HopfAlgebra

end Reduction_Support_HopfAlgebra_AntipodeAntipode
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_HopfAlgebra_AntipodeAntipode
open Coalgebra
open HopfAlgebra
open scoped TensorProduct
open scoped Coalgebra.TensorProduct
theorem HopfAlgebra.antipode_antipode {R : Type*} [CommSemiring R]
    {A : Type*} [CommSemiring A] [HopfAlgebra R A] (a : A) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (HopfAlgebra.antipode_comp_antipode' (R := R) (A := A)) a
end
end

section

namespace AbelianVarieties.NOSProofs.HopfTranslation

open scoped TensorProduct

universe u v w

namespace S17Tc1

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

noncomputable def T (g : H →ₐ[k] k) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ LinearMap.rTensor H g.toLinearMap ∘ₗ Coalgebra.comul

theorem T_apply (g : H →ₐ[k] k) (h : H) :
    T g h =
      TensorProduct.lid k H (LinearMap.rTensor H g.toLinearMap (Coalgebra.comul (R := k) h)) := rfl

theorem lid_map_eq (g : H →ₐ[k] k) (z : H ⊗[k] H) :
    Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H) z) =
      TensorProduct.lid k H (LinearMap.rTensor H g.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
      LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_id, id_eq]
  | add a b ha hb => simp only [map_add, ha, hb]

noncomputable def Sₐ : H →ₐ[k] H := HopfAlgebra.antipodeAlgHom k H

@[local simp] theorem Sₐ_apply (h : H) : Sₐ (k := k) h = HopfAlgebra.antipode k h := rfl

theorem conv_apply (x y : H →ₐ[k] k) (h : H) :
    (WithConv.toConv x * WithConv.toConv y).ofConv h =
      LinearMap.mul' k k
        (TensorProduct.map x.toLinearMap y.toLinearMap (Coalgebra.comul (R := k) h)) := by
  rw [AlgHom.convMul_apply]
  induction (Coalgebra.comul (R := k) h) using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.lift_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem comp_T (x g : H →ₐ[k] k) (h : H) :
    x (T g h) = (WithConv.toConv g * WithConv.toConv x).ofConv h := by
  rw [conv_apply, T_apply]
  induction (Coalgebra.comul (R := k) h) using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, map_smul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem convMul_compS_left (x : H →ₐ[k] k) :
    WithConv.toConv (x.comp Sₐ) * WithConv.toConv x = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro h
  rw [conv_apply, AlgHom.convOne_apply]
  have key : ∀ z : H ⊗[k] H,
      LinearMap.mul' k k (TensorProduct.map (x.comp Sₐ).toLinearMap x.toLinearMap z) =
      x (LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebra.antipode k) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        Sₐ_apply, LinearMap.rTensor_tmul, map_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [key, HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes]

theorem convMul_compS_right (x : H →ₐ[k] k) :
    WithConv.toConv x * WithConv.toConv (x.comp Sₐ) = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro h
  rw [conv_apply, AlgHom.convOne_apply]
  have key : ∀ z : H ⊗[k] H,
      LinearMap.mul' k k (TensorProduct.map x.toLinearMap (x.comp Sₐ).toLinearMap z) =
      x (LinearMap.mul' k H (LinearMap.lTensor H (HopfAlgebra.antipode k) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        Sₐ_apply, LinearMap.lTensor_tmul, map_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [key, HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes]

theorem exists_comp_T_eq (x y : H →ₐ[k] k) : ∃ g : H →ₐ[k] k, ∀ h, y h = x (T g h) := by
  refine ⟨(WithConv.toConv y * WithConv.toConv (x.comp Sₐ)).ofConv, fun h => ?_⟩
  rw [comp_T, WithConv.toConv_ofConv, mul_assoc, convMul_compS_left,
    mul_one, WithConv.ofConv_toConv]

theorem comul_lid_rTensor (b : H →ₐ[k] k) (z : H ⊗[k] H) :
    Coalgebra.comul (R := k) (TensorProduct.lid k H (LinearMap.rTensor H b.toLinearMap z)) =
      TensorProduct.lid k (H ⊗[k] H) (LinearMap.rTensor (H ⊗[k] H) b.toLinearMap
        (LinearMap.lTensor H (Coalgebra.comul (R := k)) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul c h =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, map_smul,
      LinearMap.lTensor_tmul]
  | add a c ha hc => simp only [map_add, ha, hc]

theorem threefold (a b : H →ₐ[k] k) (w : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.lid k H (LinearMap.rTensor H a.toLinearMap
      (TensorProduct.lid k (H ⊗[k] H) (LinearMap.rTensor (H ⊗[k] H) b.toLinearMap
        (TensorProduct.assoc k H H H w)))) =
    TensorProduct.lid k H (LinearMap.rTensor H
      (LinearMap.mul' k k ∘ₗ TensorProduct.map b.toLinearMap a.toLinearMap) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul z c =>
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        AlgHom.toLinearMap_apply, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, smul_smul, mul_comm (b u) (a v)]
    | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem rTensor_conv (a b : H →ₐ[k] k) (w : H ⊗[k] H) :
    LinearMap.rTensor H (WithConv.toConv b * WithConv.toConv a).ofConv.toLinearMap w =
      LinearMap.rTensor H (LinearMap.mul' k k ∘ₗ TensorProduct.map b.toLinearMap a.toLinearMap)
        (LinearMap.rTensor H (Coalgebra.comul (R := k)) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c h =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, conv_apply, LinearMap.comp_apply]
  | add a c ha hc => simp only [map_add, ha, hc]

theorem T_T (a b : H →ₐ[k] k) (h : H) :
    T a (T b h) = T (WithConv.toConv b * WithConv.toConv a).ofConv h := by
  rw [T_apply, T_apply, T_apply, comul_lid_rTensor,
    ← Coalgebra.coassoc_apply, threefold, rTensor_conv]

theorem T_one (h : H) : T (1 : WithConv (H →ₐ[k] k)).ofConv h = h := by
  rw [T_apply]
  have : LinearMap.rTensor H (WithConv.ofConv (1 : WithConv (H →ₐ[k] k))).toLinearMap
      (Coalgebra.comul (R := k) h) =
      LinearMap.rTensor H (Coalgebra.counit (R := k) (A := H)) (Coalgebra.comul (R := k) h) := by
    induction (Coalgebra.comul (R := k) h) using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        AlgHom.convOne_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    | add a c ha hc => simp only [map_add, ha, hc]
  rw [this, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

theorem T_bijective (g : H →ₐ[k] k) : Function.Bijective (T g) := by
  have h1 : ∀ h, T (g.comp Sₐ) (T g h) = h := fun h => by
    rw [T_T, convMul_compS_right, T_one]
  have h2 : ∀ h, T g (T (g.comp Sₐ) h) = h := fun h => by
    rw [T_T, convMul_compS_left, T_one]
  exact ⟨fun a b hab => by rw [← h1 a, ← h1 b, hab], fun b => ⟨T (g.comp Sₐ) b, h2 b⟩⟩

theorem T_mem (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (g : H →ₐ[k] k) (x : H) (hx : x ∈ K) : T g x ∈ K := by
  rw [T_apply]
  have hsub : ∀ z ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
      TensorProduct.lid k H (LinearMap.rTensor H g.toLinearMap z) ∈ K := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply]
      exact K.smul_mem hb _
    | zero => simp only [map_zero]; exact K.zero_mem
    | add a b _ _ ha hb => simp only [map_add]; exact K.add_mem ha hb
    | smul c a _ ha => simp only [map_smul]; exact K.smul_mem ha c
  exact hsub _ (hΔ x hx)

end S17Tc1

end HopfTranslation
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfTranslation
open scoped TensorProduct
universe u v w
open S17Tc1 in
theorem HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (τ : (H →ₐ[k] k) → (H →ₐ[k] H))
    (hτ : ∀ (g : H →ₐ[k] k) (h : H),
      τ g h = Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map g (AlgHom.id k H) (Coalgebra.comul h))) :
    (∀ g, Function.Bijective (τ g)) ∧
    (∀ (K : Subalgebra k H),
      (∀ x ∈ K, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) →
      ∀ g, ∀ x ∈ K, τ g x ∈ K) ∧
    (∀ x y : H →ₐ[k] k, ∃ g : H →ₐ[k] k, y = x.comp (τ g)) := by
  have hT : ∀ g h, τ g h = T g h := fun g h => by rw [hτ, lid_map_eq, T_apply]
  have hTf : ∀ g, (τ g : H → H) = T g := fun g => funext (hT g)
  refine ⟨fun g => ?_, fun K hΔ g x hx => ?_, fun x y => ?_⟩
  · rw [hTf]; exact T_bijective g
  · rw [hT]; exact T_mem K hΔ g x hx
  · obtain ⟨g, hg⟩ := exists_comp_T_eq x y
    exact ⟨g, AlgHom.ext fun h => by rw [AlgHom.comp_apply, hT]; exact hg h⟩
end
end

section

namespace AbelianVarieties.NOSProofs.HopfAugmentationIdeal

open Bialgebra
open Coalgebra
open TensorProduct
open Bialgebra.TensorProduct
open Coalgebra.TensorProduct

noncomputable section

namespace HopfRightTranslate

universe u v

variable (K : Type u) [Field K] (A : Type v) [CommRing A] [HopfAlgebra K A]

def rightTranslate (χ : A →ₐ[K] K) : A →ₐ[K] A :=
  (Algebra.TensorProduct.rid K K A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K A) χ).comp (comulAlgHom K A))

def antipodeAlgHom : A →ₐ[K] A := HopfAlgebra.antipodeAlgHom K A

variable {K A}

theorem antipodeAlgHom_apply (a : A) : antipodeAlgHom K A a = HopfAlgebra.antipode K a := rfl

theorem rightTranslate_apply_repr (χ : A →ₐ[K] K) (a : A) {ιrepr : Type*}
    (repr : Coalgebra.Repr K a ιrepr) :
    rightTranslate K A χ a = ∑ i ∈ repr.index, χ (repr.right i) • repr.left i := by
  change (Algebra.TensorProduct.rid K K A)
      (Algebra.TensorProduct.map (AlgHom.id K A) χ (comulAlgHom K A a)) = _
  have hcomul : comulAlgHom K A a = Coalgebra.comul (R := K) a := rfl
  rw [hcomul, ← repr.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul]

theorem sum_counit_right_smul {a : A} {ιrepr : Type*} (repr : Coalgebra.Repr K a ιrepr) :
    ∑ i ∈ repr.index, Coalgebra.counit (R := K) (repr.right i) • repr.left i = a := by
  have h := Coalgebra.sum_tmul_counit_eq (R := K) repr
  have h2 := congrArg (TensorProduct.rid K A) h
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h2
  exact h2

theorem counitAlgHom_comp_rightTranslate (χ : A →ₐ[K] K) :
    (counitAlgHom K A).comp (rightTranslate K A χ) = χ := by
  ext x
  change (counitAlgHom K A) ((Algebra.TensorProduct.rid K K A)
      (Algebra.TensorProduct.map (AlgHom.id K A) χ (comulAlgHom K A x))) = χ x
  have hcomul : comulAlgHom K A x = Coalgebra.comul (R := K) x := rfl
  rw [hcomul]
  have hmap : ((counitAlgHom K A).toLinearMap.comp
        (Algebra.TensorProduct.rid K K A).toLinearMap).comp
          (Algebra.TensorProduct.map (AlgHom.id K A) χ).toLinearMap
      = (TensorProduct.lid K K).toLinearMap.comp
          (χ.toLinearMap.lTensor K |>.comp ((Coalgebra.counit (R := K)).rTensor A)) := by
    refine TensorProduct.ext' fun a b => ?_
    change Coalgebra.counit (R := K) (χ b • a) = Coalgebra.counit (R := K) a * χ b
    rw [map_smul, smul_eq_mul, mul_comm]
  have h2 := congrArg (· (Coalgebra.comul (R := K) x)) (congrArg DFunLike.coe hmap)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    LinearEquiv.coe_toLinearMap, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul,
    TensorProduct.lid_tmul, one_smul] at h2
  exact h2

theorem rightTranslate_leftInverse (χ : A →ₐ[K] K) :
    Function.LeftInverse (rightTranslate K A (χ.comp (antipodeAlgHom K A)))
      (rightTranslate K A χ) := by
  intro a
  set ψ : A →ₐ[K] K := χ.comp (antipodeAlgHom K A)
  set R0 := ℛ K a
  rw [rightTranslate_apply_repr χ a R0, map_sum]
  simp_rw [map_smul]
  have hinner : ∀ i, rightTranslate K A ψ (R0.left i) =
      ∑ j ∈ (ℛ K (R0.left i)).index,
        ψ ((ℛ K (R0.left i)).right j) • (ℛ K (R0.left i)).left j :=
    fun i => rightTranslate_apply_repr ψ (R0.left i) (ℛ K (R0.left i))
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  set a₁ : ∀ i, Coalgebra.Repr K (R0.left i) (A × A) := fun i => ℛ K (R0.left i)
  set a₂ : ∀ i, Coalgebra.Repr K (R0.right i) (A × A) := fun i => ℛ K (R0.right i)
  have hcoassoc := Coalgebra.sum_tmul_tmul_eq (R := K) R0 a₁ a₂
  let g : A ⊗[K] A →ₗ[K] K :=
    TensorProduct.lift (((LinearMap.mul K K).comp ψ.toLinearMap).compl₂ χ.toLinearMap)
  let φ : A ⊗[K] (A ⊗[K] A) →ₗ[K] A :=
    TensorProduct.lift ((LinearMap.flip (LinearMap.lsmul K A)).compl₂ g)
  have hφ : ∀ (x y z : A), φ (x ⊗ₜ (y ⊗ₜ z)) = (ψ y * χ z) • x := by
    intro x y z
    simp only [φ, g, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.flip_apply,
      LinearMap.lsmul_apply, LinearMap.comp_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
  have hcoassoc' := congrArg φ hcoassoc
  simp only [map_sum, hφ] at hcoassoc'
  calc ∑ i ∈ R0.index, ∑ j ∈ (a₁ i).index,
          (χ (R0.right i) * ψ ((a₁ i).right j)) • (a₁ i).left j
      = ∑ i ∈ R0.index, ∑ j ∈ (a₁ i).index,
          (ψ ((a₁ i).right j) * χ (R0.right i)) • (a₁ i).left j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
    _ = ∑ i ∈ R0.index, ∑ j ∈ (a₂ i).index,
          (ψ ((a₂ i).left j) * χ ((a₂ i).right j)) • R0.left i := hcoassoc'
    _ = ∑ i ∈ R0.index,
          (∑ j ∈ (a₂ i).index, ψ ((a₂ i).left j) * χ ((a₂ i).right j)) • R0.left i := by
        simp_rw [Finset.sum_smul]
    _ = ∑ i ∈ R0.index, (counit (R := K) (R0.right i)) • R0.left i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp_rw [ψ, AlgHom.comp_apply, antipodeAlgHom_apply, ← map_mul, ← map_sum]
        rw [HopfAlgebra.sum_antipode_mul_eq_smul (a₂ i), map_smul, map_one, smul_eq_mul,
          mul_one]
    _ = a := sum_counit_right_smul R0

theorem rightTranslate_rightInverse (χ : A →ₐ[K] K) :
    Function.RightInverse (rightTranslate K A (χ.comp (antipodeAlgHom K A)))
      (rightTranslate K A χ) := by
  intro a
  set ψ : A →ₐ[K] K := χ.comp (antipodeAlgHom K A)
  set R0 := ℛ K a
  rw [rightTranslate_apply_repr ψ a R0, map_sum]
  simp_rw [map_smul]
  have hinner : ∀ i, rightTranslate K A χ (R0.left i) =
      ∑ j ∈ (ℛ K (R0.left i)).index,
        χ ((ℛ K (R0.left i)).right j) • (ℛ K (R0.left i)).left j :=
    fun i => rightTranslate_apply_repr χ (R0.left i) (ℛ K (R0.left i))
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  set a₁ : ∀ i, Coalgebra.Repr K (R0.left i) (A × A) := fun i => ℛ K (R0.left i)
  set a₂ : ∀ i, Coalgebra.Repr K (R0.right i) (A × A) := fun i => ℛ K (R0.right i)
  have hcoassoc := Coalgebra.sum_tmul_tmul_eq (R := K) R0 a₁ a₂
  let g : A ⊗[K] A →ₗ[K] K :=
    TensorProduct.lift (((LinearMap.mul K K).comp χ.toLinearMap).compl₂ ψ.toLinearMap)
  let φ : A ⊗[K] (A ⊗[K] A) →ₗ[K] A :=
    TensorProduct.lift ((LinearMap.flip (LinearMap.lsmul K A)).compl₂ g)
  have hφ : ∀ (x y z : A), φ (x ⊗ₜ (y ⊗ₜ z)) = (χ y * ψ z) • x := by
    intro x y z
    simp only [φ, g, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.flip_apply,
      LinearMap.lsmul_apply, LinearMap.comp_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
  have hcoassoc' := congrArg φ hcoassoc
  simp only [map_sum, hφ] at hcoassoc'
  calc ∑ i ∈ R0.index, ∑ j ∈ (a₁ i).index,
          (ψ (R0.right i) * χ ((a₁ i).right j)) • (a₁ i).left j
      = ∑ i ∈ R0.index, ∑ j ∈ (a₁ i).index,
          (χ ((a₁ i).right j) * ψ (R0.right i)) • (a₁ i).left j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
    _ = ∑ i ∈ R0.index, ∑ j ∈ (a₂ i).index,
          (χ ((a₂ i).left j) * ψ ((a₂ i).right j)) • R0.left i := hcoassoc'
    _ = ∑ i ∈ R0.index,
          (∑ j ∈ (a₂ i).index, χ ((a₂ i).left j) * ψ ((a₂ i).right j)) • R0.left i := by
        simp_rw [Finset.sum_smul]
    _ = ∑ i ∈ R0.index, (counit (R := K) (R0.right i)) • R0.left i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp_rw [ψ, AlgHom.comp_apply, antipodeAlgHom_apply, ← map_mul, ← map_sum]
        rw [HopfAlgebra.sum_mul_antipode_eq_smul (a₂ i), map_smul, map_one, smul_eq_mul,
          mul_one]
    _ = a := sum_counit_right_smul R0

def rightTranslateEquiv (χ : A →ₐ[K] K) : A ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom (rightTranslate K A χ)
    (rightTranslate K A (χ.comp (antipodeAlgHom K A)))
    (AlgHom.ext (rightTranslate_rightInverse χ))
    (AlgHom.ext (rightTranslate_leftInverse χ))

theorem rightTranslateEquiv_apply (χ : A →ₐ[K] K) (a : A) :
    rightTranslateEquiv χ a = rightTranslate K A χ a := rfl

theorem comap_ker_counitAlgHom_rightTranslate (χ : A →ₐ[K] K) :
    (RingHom.ker (counitAlgHom K A).toRingHom).comap (rightTranslate K A χ).toRingHom
      = RingHom.ker χ.toRingHom := by
  ext a
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have := DFunLike.congr_fun (counitAlgHom_comp_rightTranslate χ) a
  simp only [AlgHom.comp_apply] at this
  rw [this]

end HopfRightTranslate

end

end HopfAugmentationIdeal
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfAugmentationIdeal
open Bialgebra
open Coalgebra
open TensorProduct
open Bialgebra.TensorProduct
open Coalgebra.TensorProduct
theorem HopfAlgebra.exists_algEquiv_comap_ker_counitAlgHom_eq_ker_algHom
    (K : Type*) [Field K]
    (A : Type*) [CommRing A] [HopfAlgebra K A] (χ : A →ₐ[K] K) :
    ∃ e : A ≃ₐ[K] A,
      (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom).comap e.toRingEquiv.toRingHom
        = RingHom.ker χ.toRingHom := by
  refine ⟨HopfRightTranslate.rightTranslateEquiv χ, ?_⟩
  change (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom).comap
      (HopfRightTranslate.rightTranslate K A χ).toRingHom = RingHom.ker χ.toRingHom
  exact HopfRightTranslate.comap_ker_counitAlgHom_rightTranslate χ
end
end

end Src_DotTwoGroupLikePort02

section Src_DotTwoNYLL05

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

universe u v

namespace P2mDimFormula

open Ideal Polynomial

private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun l => ?_
    obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr
      hlt)
    exact Ideal.under_lt_under_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)

theorem height_le_height_under_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) [P.IsPrime] :
    P.height ≤ (P.under R).height := by
  have : (P.under R).IsPrime := inferInstance
  rw [show P.height = Order.height (⟨P, ‹_›⟩ : PrimeSpectrum S) from
      PrimeSpectrum.height_eq_orderHeight ⟨P, _⟩,
    show (P.under R).height = Order.height (⟨P.under R, ‹_›⟩ : PrimeSpectrum R) from
      PrimeSpectrum.height_eq_orderHeight ⟨P.under R, _⟩]
  have hf : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr
      hlt)
    exact Ideal.under_lt_under_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)
  exact Order.height_le_height_apply_of_strictMono _ hf ⟨P, ‹_›⟩

theorem height_eq_height_under_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S] [Algebra.IsIntegral R S]
      [Algebra.HasGoingDown R S]
    (P : Ideal S) [P.IsPrime] : P.height = (P.under R).height := by
  refine le_antisymm (height_le_height_under_of_isIntegral P) ?_
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P]
  exact le_self_add

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_cast

theorem height_eq_of_isMaximal_mvPolynomial (k : Type u) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hle : (M.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 0) k) :=
      Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
    rw [ringKrullDim_mvPolynomial_fin] at hle
    have : M.height ≤ 0 := by exact_mod_cast hle
    simpa using this
  | succ n ih =>
    intro M hM
    have := hM
    let e : MvPolynomial (Fin (n + 1)) k ≃+* (MvPolynomial (Fin n) k)[X] :=
      (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let M' : Ideal (MvPolynomial (Fin n) k)[X] := M.map e
    have hM' : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p : Ideal (MvPolynomial (Fin n) k) := M'.under (MvPolynomial (Fin n) k)
    have : M'.LiesOver p := ⟨rfl⟩
    have hp : p.IsMaximal := by
      have : p = M'.comap (C : MvPolynomial (Fin n) k →+* (MvPolynomial (Fin n) k)[X]) := by
        simp only [p, Ideal.under_def, Polynomial.algebraMap_eq]
      rw [this]
      exact Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have h1 : M'.height = p.height + 1 := Polynomial.height_eq_height_add_one p M'
    have h2 : p.height = n := ih p hp
    have h3 : M'.height = M.height := RingEquiv.height_map e M
    rw [← h3, h1, h2]
    norm_cast

theorem height_eq_ringKrullDim_of_isMaximal (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have hint : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim : ringKrullDim A = s := by
    rw [← ringKrullDim_mvPolynomial_fin k s]
    exact (ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) hinj).symm
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top) ?_
  let m' : Ideal (MvPolynomial (Fin s) k) := m.under (MvPolynomial (Fin s) k)
  have h1 : m'.height = s := height_eq_of_isMaximal_mvPolynomial k s m' inferInstance
  have h2 : m.height = m'.height + _ := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m' m
  have h3 : (s : ℕ∞) ≤ m.height := by
    rw [h2, h1]; exact le_self_add
  rw [hdim]
  exact_mod_cast h3

theorem ringKrullDim_quotient_radical {A : Type v} [CommRing A] (I : Ideal A) :
    ringKrullDim (A ⧸ I.radical) = ringKrullDim (A ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

theorem ringKrullDim_quotient_radical_span_add_one (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    {f : A} (hf : f ≠ 0) (hfm : f ∈ m) :
    ringKrullDim (A ⧸ (Ideal.span {f}).radical) + 1 = ringKrullDim A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  rw [ringKrullDim_quotient_radical]
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf) (height_eq_ringKrullDim_of_isMaximal k m) hfm

theorem exists_ringKrullDim_eq_natCast (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  refine ⟨s, ?_⟩
  rw [← ringKrullDim_mvPolynomial_fin k s]
  exact (ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) hinj).symm

theorem height_head_add_length_le {α : Type*} [Preorder α] (p : LTSeries α) :
    Order.height p.head + p.length ≤ Order.height p.last := by
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ Order.height p.head →
      ((n + p.length : ℕ) : ℕ∞) ≤ Order.height p.last := by
    intro n hn
    obtain ⟨q, hlast, hlen⟩ := Order.exists_series_of_le_height p.head hn
    have h := Order.length_le_height_last (p := q.smash p hlast)
    rw [RelSeries.last_smash, RelSeries.smash_length, hlen] at h
    exact h
  cases hh : Order.height p.head with
  | top =>
    have : Order.height p.last = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have := key m (by rw [hh]; exact le_top)
      exact le_trans (by exact_mod_cast Nat.le_add_right m p.length) this
    rw [this]; exact le_top
  | coe m =>
    have := key m (by rw [hh])
    exact_mod_cast this

theorem height_map_mk_add_height_le {A : Type v} [CommRing A] (P₁ P : Ideal A) [P₁.IsPrime]
    [P.IsPrime] (h : P₁ ≤ P) [hP : (P.map (Ideal.Quotient.mk P₁)).IsPrime] :
    (P.map (Ideal.Quotient.mk P₁)).height + P₁.height ≤ P.height := by
  rw [show (P.map (Ideal.Quotient.mk P₁)).height =
      Order.height (⟨P.map (Ideal.Quotient.mk P₁), hP⟩ : PrimeSpectrum (A ⧸ P₁)) from
      PrimeSpectrum.height_eq_orderHeight ⟨_, hP⟩,
    show P₁.height = Order.height (⟨P₁, ‹_›⟩ : PrimeSpectrum A) from
      PrimeSpectrum.height_eq_orderHeight ⟨P₁, _⟩,
    show P.height = Order.height (⟨P, ‹_›⟩ : PrimeSpectrum A) from
      PrimeSpectrum.height_eq_orderHeight ⟨P, _⟩]
  set xb : PrimeSpectrum (A ⧸ P₁) := ⟨P.map (Ideal.Quotient.mk P₁), hP⟩ with hxb
  set f := PrimeSpectrum.comap (Ideal.Quotient.mk P₁) with hfdef
  have hf : StrictMono f := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  have hfx : f xb = ⟨P, ‹_›⟩ := by
    apply PrimeSpectrum.ext
    change (P.map (Ideal.Quotient.mk P₁)).comap (Ideal.Quotient.mk P₁) = P
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr h
  have hhead : ∀ y : PrimeSpectrum (A ⧸ P₁), (⟨P₁, ‹_›⟩ : PrimeSpectrum A) ≤ f y := by
    intro y
    change P₁ ≤ y.asIdeal.comap (Ideal.Quotient.mk P₁)
    intro a ha
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ Order.height xb →
      (n : ℕ∞) + Order.height (⟨P₁, ‹_›⟩ : PrimeSpectrum A) ≤
        Order.height (⟨P, ‹_›⟩ : PrimeSpectrum A) := by
    intro n hn
    obtain ⟨q, hlast, hlen⟩ := Order.exists_series_of_le_height xb hn
    let q' : LTSeries (PrimeSpectrum A) := q.map f hf
    have h1 := height_head_add_length_le q'
    rw [LTSeries.last_map, hlast, hfx, LTSeries.head_map] at h1
    have h2 : Order.height (⟨P₁, ‹_›⟩ : PrimeSpectrum A) ≤ Order.height (f q.head) :=
      Order.height_mono (hhead _)
    have hlen' : q'.length = n := by simp [q', hlen]
    rw [hlen'] at h1
    calc (n : ℕ∞) + Order.height (⟨P₁, ‹_›⟩ : PrimeSpectrum A)
        ≤ n + Order.height (f q.head) := add_le_add le_rfl h2
      _ = Order.height (f q.head) + n := add_comm _ _
      _ ≤ _ := h1
  cases hh : Order.height xb with
  | top =>
    have : Order.height (⟨P, ‹_›⟩ : PrimeSpectrum A) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      exact le_trans le_self_add (key m (by rw [hh]; exact le_top))
    rw [this]; exact le_top
  | coe m => exact key m (by rw [hh])

theorem ringKrullDim_quotient_eq_coheight {A : Type v} [CommRing A] (P : Ideal A) [P.IsPrime] :
    ringKrullDim (A ⧸ P) = Order.coheight (⟨P, ‹_›⟩ : PrimeSpectrum A) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  apply Order.krullDim_eq_of_orderIso
  refine Set.orderIsoOfEq _ _ ?_
  ext q
  simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal,
    SetLike.coe_subset_coe]

theorem height_add_ringKrullDim_quotient_le {A : Type v} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) ≤ ringKrullDim A := by
  have : Nonempty (PrimeSpectrum A) := ⟨⟨P, ‹_›⟩⟩
  rw [ringKrullDim_quotient_eq_coheight,
    show P.height = Order.height (⟨P, ‹_›⟩ : PrimeSpectrum A) from
      PrimeSpectrum.height_eq_orderHeight ⟨P, _⟩,
    ← WithBot.coe_add, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a : PrimeSpectrum A =>
    Order.height a + Order.coheight a) ⟨P, ‹_›⟩)

theorem ringKrullDim_quotient_add_one_of_height_eq_one (k : Type u) {A : Type v} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have hint : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set B := MvPolynomial (Fin s) k with hB
  let p : Ideal B := P.comap (algebraMap B A)
  have hp : p.height = 1 := by
    rw [← hP]; exact (height_eq_height_under_of_hasGoingDown (R := B) P).symm
  have hp0 : p ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.height_bot] at hp
    exact zero_ne_one hp
  obtain ⟨f, hfp, hfprime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p.IsPrime)
    hp0
  have hf0 : f ≠ 0 := hfprime.ne_zero
  have hfP : (Ideal.span {f} : Ideal B).IsPrime :=
    (Ideal.span_singleton_prime hf0).mpr hfprime
  have hspan : Ideal.span {f} = p := by
    refine Ideal.eq_of_le_of_height_le (Ideal.span {f})
      ((Ideal.span_singleton_le_iff_mem _).mpr hfp) ?_
    rw [hp]
    have h01 : (⊥ : Ideal B) < Ideal.span {f} := by
      rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
      exact hf0
    have := Ideal.height_add_one_le_of_lt_of_isPrime h01
    rw [Ideal.height_bot, zero_add] at this
    exact this
  obtain ⟨M, hMmax, hpM⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  have := hMmax
  have hdimB : ringKrullDim (B ⧸ p) + 1 = ringKrullDim B := by
    have h1 := ringKrullDim_quotient_radical_span_add_one k M hf0 (hpM hfp)
    rwa [Ideal.IsPrime.radical hfP, hspan] at h1
  have hdimA : ringKrullDim A = ringKrullDim B :=
    (ringKrullDim_eq_of_isIntegral_of_injective (R := B) (S := A) hinj).symm
  have hdimQ : ringKrullDim (A ⧸ P) = ringKrullDim (B ⧸ p) := by
    have : Algebra.IsIntegral (B ⧸ p) (A ⧸ P) := Algebra.IsIntegral.quotient
    exact (ringKrullDim_eq_of_isIntegral_of_injective (R := B ⧸ p) (S := A ⧸ P)
      Ideal.algebraMap_quotient_injective).symm
  rw [hdimA, hdimQ, hdimB]

theorem main (k : Type u) [Field k] : ∀ (n : ℕ) {A : Type v} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A], ringKrullDim A = n → ∀ (P : Ideal A) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hA P _
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine le_antisymm (height_add_ringKrullDim_quotient_le P) ?_
  by_cases hP0 : P = ⊥
  · subst hP0
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    change ringKrullDim A ≤ 0 + ringKrullDim A
    rw [zero_add]
  obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨P₁, hP₁min, hP₁P⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem P).mpr hfP)
  have hP₁ : P₁.IsPrime := hP₁min.1.1
  have hP₁ne : P₁ ≠ ⊥ := by
    intro h
    have hfP₁ : f ∈ P₁ := hP₁min.1.2 (Ideal.mem_span_singleton_self f)
    rw [h] at hfP₁
    exact hf0 ((Submodule.mem_bot A).mp hfP₁)
  have hht1 : P₁.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP₁min) ?_
    have h01 : (⊥ : Ideal A) < P₁ := bot_lt_iff_ne_bot.mpr hP₁ne
    have := Ideal.height_add_one_le_of_lt_of_isPrime h01
    rwa [Ideal.height_bot, zero_add] at this
  have hdrop := ringKrullDim_quotient_add_one_of_height_eq_one k P₁ hht1
  have : Nontrivial (A ⧸ P₁) := Ideal.Quotient.nontrivial_iff.mpr hP₁.ne_top
  have : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P₁)
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P)
  have hmn : m + 1 = n := by
    rw [hm, hA] at hdrop
    exact_mod_cast hdrop
  have hPb : (P.map (Ideal.Quotient.mk P₁)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hIH := ih m (by omega) hm (P.map (Ideal.Quotient.mk P₁))
  have hqq : ringKrullDim ((A ⧸ P₁) ⧸ P.map (Ideal.Quotient.mk P₁)) = ringKrullDim (A ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hP₁P)
  rw [hqq, hm, he] at hIH
  have hhtq := height_map_mk_add_height_le P₁ P hP₁P
  rw [hht1] at hhtq
  have h1 : (P.map (Ideal.Quotient.mk P₁)).height + (e : ℕ∞) = m := by exact_mod_cast hIH
  have key : ((n : ℕ) : ℕ∞) ≤ P.height + e := by
    calc ((n : ℕ) : ℕ∞) = m + 1 := by exact_mod_cast hmn.symm
      _ = (P.map (Ideal.Quotient.mk P₁)).height + e + 1 := by rw [h1]
      _ = ((P.map (Ideal.Quotient.mk P₁)).height + 1) + e := add_right_comm _ _ _
      _ ≤ P.height + e := add_le_add hhtq le_rfl
  rw [hA, he]
  exact_mod_cast key

end P2mDimFormula

end Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
universe u v
theorem Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  have : Nontrivial A := inferInstance
  obtain ⟨n, hn⟩ := P2mDimFormula.exists_ringKrullDim_eq_natCast k A
  exact P2mDimFormula.main k n hn P
end
end ProofImplementation

end Src_DotTwoNYLL05

section Src_DotTwoTamePort006

namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

abbrev decompositionGroup (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  A.decompositionSubgroup K

abbrev inertiaGroup (A : ValuationSubring L) :
    Subgroup (decompositionGroup K A) :=
  A.inertiaSubgroup K

abbrev residueAction (A : ValuationSubring L) :
    decompositionGroup K A →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  MulSemiringAction.toRingAut
    (A.decompositionSubgroup K) (IsLocalRing.ResidueField A)

theorem residueAction_ker (A : ValuationSubring L) :
    MonoidHom.ker (residueAction K A) = inertiaGroup K A := by
  rfl

instance inertiaGroup_normal (A : ValuationSubring L) :
    (inertiaGroup K A).Normal := by
  rw [← residueAction_ker (K := K) A]
  infer_instance

def automorphismUnitQuotient
    (A : ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    Lˣ :=
  Units.mapEquiv ((σ : L ≃ₐ[K] L).toMulEquiv) x / x

@[simp] theorem automorphismUnitQuotient_one
    (A : ValuationSubring L) (x : Lˣ) :
    automorphismUnitQuotient K A 1 x = 1 := by
  ext
  simp [automorphismUnitQuotient]

theorem automorphismUnitQuotient_mul
    (A : ValuationSubring L) (σ τ : decompositionGroup K A) (x : Lˣ) :
    automorphismUnitQuotient K A (σ * τ) x =
      automorphismUnitQuotient K A σ
        (Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) x) *
      automorphismUnitQuotient K A τ x := by
  ext
  simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]

def ramificationGroup (A : ValuationSubring L) :
    Subgroup (inertiaGroup K A) where
  carrier :=
    {σ | ∀ x : Lˣ,
      automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
        A.principalUnitGroup}
  one_mem' := by
    intro x
    have hmap : Units.mapEquiv (AlgEquiv.toMulEquiv (1 : L ≃ₐ[K] L)) x = x := by
      ext
      rfl
    simp [automorphismUnitQuotient, hmap]
  mul_mem' := by
    intro σ τ hσ hτ x
    change
      automorphismUnitQuotient K A ((σ * τ : inertiaGroup K A) : decompositionGroup K A) x ∈
        A.principalUnitGroup
    have hx :
        automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x) *
          automorphismUnitQuotient K A (τ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.mul_mem
      (hσ (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x))
      (hτ x)
    simpa [automorphismUnitQuotient_mul] using hx
  inv_mem' := by
    intro σ hσ x
    let y : Lˣ :=
      Units.mapEquiv
        ((((σ : decompositionGroup K A)⁻¹ : decompositionGroup K A) :
          L ≃ₐ[K] L).toMulEquiv) x
    have hy :
        automorphismUnitQuotient K A (σ : decompositionGroup K A) y ∈
          A.principalUnitGroup :=
      hσ y
    have hyinv :
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.inv_mem hy
    have hquot :
        automorphismUnitQuotient K A
            ((σ⁻¹ : inertiaGroup K A) : decompositionGroup K A) x =
          (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ := by
      ext
      simp [automorphismUnitQuotient, y, div_eq_mul_inv]
    rw [hquot]
    exact hyinv

@[simp] theorem mem_ramificationGroup_iff
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    σ ∈ ramificationGroup K A ↔
      ∀ x : Lˣ,
        automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
  Iff.rfl

abbrev decompositionField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (decompositionGroup K A)

@[simp] theorem mem_decompositionField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ decompositionField K A ↔
      ∀ σ ∈ decompositionGroup K A, σ x = x := by
  exact IntermediateField.mem_fixedField_iff
    (H := decompositionGroup K A) x

abbrev inertiaGroupInAut (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (decompositionGroup K A).subtype (inertiaGroup K A)

def inertiaGroupToAut (A : ValuationSubring L) :
    inertiaGroup K A →* (L ≃ₐ[K] L) :=
  (decompositionGroup K A).subtype.comp (inertiaGroup K A).subtype

@[simp] theorem inertiaGroupToAut_apply
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupToAut (K := K) A σ =
      ((σ : decompositionGroup K A) : L ≃ₐ[K] L) :=
  rfl

abbrev inertiaField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (inertiaGroupInAut K A)

@[simp] theorem mem_inertiaField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ inertiaField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h ((σ : decompositionGroup K A) : L ≃ₐ[K] L)
      ⟨(σ : decompositionGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

theorem inertiaGroupInAut_le_decompositionGroup
    (A : ValuationSubring L) :
    inertiaGroupInAut K A ≤ decompositionGroup K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact τ.property

abbrev ramificationGroupInAut (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (inertiaGroupToAut (K := K) A) (ramificationGroup K A)

abbrev ramificationField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (ramificationGroupInAut K A)

@[simp] theorem mem_ramificationField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ ramificationField K A ↔
      ∀ σ : ramificationGroup K A,
        (((σ : inertiaGroup K A) : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [ramificationField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h (inertiaGroupToAut (K := K) A (σ : inertiaGroup K A))
      ⟨(σ : inertiaGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

theorem ramificationGroupInAut_le_inertiaGroupInAut
    (A : ValuationSubring L) :
    ramificationGroupInAut K A ≤ inertiaGroupInAut K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

theorem inertiaField_le_ramificationField
    (A : ValuationSubring L) :
    inertiaField K A ≤ ramificationField K A :=
  IntermediateField.fixedField_le
    (ramificationGroupInAut_le_inertiaGroupInAut (K := K) A)

abbrev ramificationFieldOverInertiaField
    (A : ValuationSubring L) :
    IntermediateField (inertiaField K A) L :=
  IntermediateField.extendScalars
    (inertiaField_le_ramificationField (K := K) A)

@[simp] theorem ramificationFieldOverInertiaField_restrictScalars
    (A : ValuationSubring L) :
    (ramificationFieldOverInertiaField K A).restrictScalars K =
      ramificationField K A :=
  rfl

def ramificationGroupEquivInAut
    (A : ValuationSubring L) :
    ramificationGroup K A ≃* ramificationGroupInAut K A :=
  (ramificationGroup K A).equivMapOfInjective
    (inertiaGroupToAut (K := K) A)
    (by
      intro σ τ h
      apply Subtype.ext
      apply Subtype.ext
      simpa [inertiaGroupToAut] using h)

theorem ramificationField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (ramificationField K A).fixingSubgroup = ramificationGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (ramificationGroupInAut K A)

def ramificationGroupEquivGalRamificationField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    ramificationGroup K A ≃* (L ≃ₐ[ramificationField K A] L) :=
  (ramificationGroupEquivInAut (K := K) A).trans
    (IntermediateField.subgroupEquivAlgEquiv (ramificationGroupInAut K A))

theorem decompositionField_le_inertiaField
    (A : ValuationSubring L) :
    decompositionField K A ≤ inertiaField K A :=
  IntermediateField.fixedField_le
    (inertiaGroupInAut_le_decompositionGroup (K := K) A)

theorem decompositionField_le_ramificationField
    (A : ValuationSubring L) :
    decompositionField K A ≤ ramificationField K A :=
  (decompositionField_le_inertiaField (K := K) A).trans
    (inertiaField_le_ramificationField (K := K) A)

abbrev ramificationFieldOverDecompositionField
    (A : ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_ramificationField (K := K) A)

@[simp] theorem ramificationFieldOverDecompositionField_restrictScalars
    (A : ValuationSubring L) :
    (ramificationFieldOverDecompositionField K A).restrictScalars K =
      ramificationField K A :=
  rfl

abbrev inertiaFieldOverDecompositionField
    (A : ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_inertiaField (K := K) A)

@[simp] theorem mem_inertiaFieldOverDecompositionField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ inertiaFieldOverDecompositionField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaFieldOverDecompositionField, IntermediateField.mem_extendScalars,
    mem_inertiaField_iff]

@[simp] theorem inertiaFieldOverDecompositionField_restrictScalars
    (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).restrictScalars K =
      inertiaField K A :=
  rfl

theorem decompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (decompositionField K A).fixingSubgroup = decompositionGroup K A :=
  IntermediateField.fixingSubgroup_fixedField (decompositionGroup K A)

def decompositionGroupEquivGalDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ≃* (L ≃ₐ[decompositionField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (decompositionGroup K A)

instance decompositionField_isGalois
    [FiniteDimensional K L] (A : ValuationSubring L) :
    IsGalois (decompositionField K A) L :=
  IsGalois.of_fixed_field L (decompositionGroup K A)

@[simp] theorem decompositionGroupEquivGalDecompositionField_of_finiteDimensional_apply
    [FiniteDimensional K L] (A : ValuationSubring L)
    (σ : decompositionGroup K A) (x : L) :
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional (K := K) A σ x =
      ((σ : L ≃ₐ[K] L) x) :=
  rfl

abbrev inertiaGroupOverDecompositionField
    [FiniteDimensional K L] (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[decompositionField K A] L) :=
  Subgroup.map
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A).toMonoidHom
    (inertiaGroup K A)

@[simp] theorem mem_inertiaGroupOverDecompositionField_iff
    [FiniteDimensional K L] (A : ValuationSubring L)
    (σ : L ≃ₐ[decompositionField K A] L) :
    σ ∈ inertiaGroupOverDecompositionField (K := K) A ↔
      ∃ τ : inertiaGroup K A,
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
          (K := K) A (τ : decompositionGroup K A) = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

instance inertiaGroupOverDecompositionField_normal
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaGroupOverDecompositionField (K := K) A).Normal := by
  let e :=
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A
  simpa [inertiaGroupOverDecompositionField, e] using
    (Subgroup.Normal.map (inertiaGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

theorem inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    IntermediateField.fixedField
        (inertiaGroupOverDecompositionField (K := K) A) =
      inertiaFieldOverDecompositionField K A := by
  ext x
  rw [IntermediateField.mem_fixedField_iff,
    mem_inertiaFieldOverDecompositionField_iff]
  constructor
  · intro hx τ
    have hτ :
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
            (K := K) A (τ : decompositionGroup K A) ∈
          inertiaGroupOverDecompositionField (K := K) A := by
      exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩
    simpa using hx
      (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
        (K := K) A (τ : decompositionGroup K A)) hτ
  · intro hx σ hσ
    rcases
      (mem_inertiaGroupOverDecompositionField_iff (K := K) A σ).mp hσ with
      ⟨τ, rfl⟩
    simpa using hx τ

theorem inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).fixingSubgroup =
      inertiaGroupOverDecompositionField (K := K) A := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IntermediateField.fixingSubgroup_fixedField
      (inertiaGroupOverDecompositionField (K := K) A)

def
inertiaGroupOverDecompositionFieldEquivGalInertiaFieldOverDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    inertiaGroupOverDecompositionField (K := K) A ≃*
      (L ≃ₐ[inertiaFieldOverDecompositionField K A] L) :=
  (MulEquiv.subgroupCongr
      (inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
        (K := K) A).symm).trans
    (IntermediateField.fixingSubgroupEquiv
      (inertiaFieldOverDecompositionField K A))

def decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IsGalois.normalAutEquivQuotient
      (inertiaGroupOverDecompositionField (K := K) A)

def decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A :=
  QuotientGroup.congr
    (inertiaGroup K A)
    (inertiaGroupOverDecompositionField (K := K) A)
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A)
    rfl

def decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) :=
  (decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    (K := K) A).trans
    (decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
      (K := K) A)

theorem inertiaField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaField K A).fixingSubgroup = inertiaGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (inertiaGroupInAut K A)

def inertiaGroupInAutEquivGalInertiaField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    inertiaGroupInAut K A ≃* (L ≃ₐ[inertiaField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (inertiaGroupInAut K A)

section IntermediateFieldFunctoriality

variable {M : Type*} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

def restrictAutomorphismScalars : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L) where
  toFun σ :=
    { σ with
      commutes' := by
        intro a
        simp [IsScalarTower.algebraMap_eq K M L, σ.commutes (algebraMap K M a)] }
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_decompositionGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : L ≃ₐ[M] L) :
    restrictAutomorphismScalars (K := K) (M := M) σ ∈ decompositionGroup K A ↔
      σ ∈ decompositionGroup M A := by
  rfl

theorem decompositionGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (decompositionGroup M A) =
      decompositionGroup K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

def decompositionGroupRestrictScalars
    (A : ValuationSubring L) :
    decompositionGroup M A →* decompositionGroup K A where
  toFun σ :=
    ⟨restrictAutomorphismScalars (K := K) (M := M) σ,
      (mem_decompositionGroup_restrictScalars_iff
        (K := K) (M := M) A σ).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_inertiaGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : decompositionGroup M A) :
    decompositionGroupRestrictScalars (K := K) (M := M) A σ ∈ inertiaGroup K A ↔
      σ ∈ inertiaGroup M A := by
  rfl

theorem inertiaGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (decompositionGroupRestrictScalars (K := K) (M := M) A)
        (inertiaGroup M A) =
      inertiaGroup K A ⊓
        (decompositionGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

def inertiaGroupRestrictScalars
    (A : ValuationSubring L) :
    inertiaGroup M A →* inertiaGroup K A where
  toFun σ :=
    ⟨decompositionGroupRestrictScalars (K := K) (M := M) A
        (σ : decompositionGroup M A),
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A (σ : decompositionGroup M A)).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_ramificationGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : inertiaGroup M A) :
    inertiaGroupRestrictScalars (K := K) (M := M) A σ ∈ ramificationGroup K A ↔
      σ ∈ ramificationGroup M A := by
  constructor
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ] at hx
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ]

theorem ramificationGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (inertiaGroupRestrictScalars (K := K) (M := M) A)
        (ramificationGroup M A) =
      ramificationGroup K A ⊓
        (inertiaGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

end IntermediateFieldFunctoriality

theorem inertia_subtype_mulExact_residueAction
    (A : ValuationSubring L) :
    Function.MulExact (inertiaGroup K A).subtype (residueAction K A) := by
  rw [MonoidHom.mulExact_iff, residueAction_ker]
  exact (Subgroup.range_subtype _).symm

def quotientInertiaEquivResidueActionRange
    (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (residueAction K A).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (residueAction_ker K A).symm).trans
    (QuotientGroup.quotientKerEquivRange (residueAction K A))

@[simp] theorem quotientInertiaEquivResidueActionRange_mk
    (A : ValuationSubring L) (σ : decompositionGroup K A) :
    quotientInertiaEquivResidueActionRange (K := K) A
        (QuotientGroup.mk' (inertiaGroup K A) σ) =
      (residueAction K A).rangeRestrict σ :=
  rfl

def galInertiaFieldOverDecompositionEquivResidueActionRange_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) ≃*
      (residueAction K A).range :=
  (decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    (K := K) A).symm.trans
    (quotientInertiaEquivResidueActionRange (K := K) A)

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end Src_DotTwoTamePort006

section Src_DotTwoTamePort046

namespace ValuationTheory

noncomputable section

universe u v

namespace ValuationSubring

theorem charP {K : Type u} [Field K] (R : ValuationSubring K) (p : ℕ) [CharP K p] :
    CharP R p :=
  SubsemiringClass.charP_iff.2 ‹CharP K p›

end ValuationSubring

namespace DiscreteValuationField

structure DVF (K : Type u) [Field K] where

  ValueGroup : Type v

  [instValueGroup : LinearOrderedCommGroupWithZero ValueGroup]

  valuation : Valuation K ValueGroup

  [instRankOneDiscrete : valuation.IsRankOneDiscrete]

instance DVF.instValueGroup_inst {K : Type u} [Field K] (D : DVF.{u, v} K) :
    LinearOrderedCommGroupWithZero D.ValueGroup := D.instValueGroup

instance DVF.instRankOneDiscrete_inst {K : Type u} [Field K] (D : DVF.{u, v} K) :
    D.valuation.IsRankOneDiscrete := D.instRankOneDiscrete

namespace DVF

variable {K : Type u} [Field K]

abbrev valuationSubring (F : DVF.{u, v} K) : Type u :=
  F.valuation.valuationSubring

instance valuationSubring.commRing (F : DVF.{u, v} K) :
    CommRing F.valuationSubring :=
  ValuationSubring.instCommRingSubtypeMem F.valuation.valuationSubring

instance valuationSubring.isLocalRing (F : DVF.{u, v} K) :
    IsLocalRing F.valuationSubring :=
  ValuationSubring.isLocalRing F.valuation.valuationSubring

instance valuationSubring.isDomain (F : DVF.{u, v} K) :
    IsDomain F.valuationSubring :=
  ValuationSubring.instIsDomainSubtypeMem F.valuation.valuationSubring

abbrev maximalIdeal (F : DVF.{u, v} K) : Ideal F.valuationSubring :=
  IsLocalRing.maximalIdeal F.valuationSubring

abbrev residueField (F : DVF.{u, v} K) : Type u :=
  IsLocalRing.ResidueField F.valuationSubring

instance residueField.field (F : DVF.{u, v} K) : Field F.residueField :=
  IsLocalRing.ResidueField.field F.valuation.valuationSubring

abbrev residueMap (F : DVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  IsLocalRing.residue F.valuationSubring

theorem valuationSubring_isDiscreteValuationRing (F : DVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  Valuation.valuationSubring_isDiscreteValuationRing F.valuation

theorem valuationSubring_isFractionRing (F : DVF.{u, v} K) :
    IsFractionRing F.valuationSubring K :=
  (Valuation.valuationSubring.integers (v := F.valuation)).isFractionRing

theorem valuationSubring_isIntegrallyClosed (F : DVF.{u, v} K) :
    IsIntegrallyClosed F.valuationSubring := by
  change IsIntegrallyClosed F.valuation.valuationSubring
  infer_instance

theorem valuationSubring_isNoetherianRing (F : DVF.{u, v} K) :
    IsNoetherianRing F.valuationSubring := by
  have : IsDiscreteValuationRing F.valuationSubring :=
    F.valuationSubring_isDiscreteValuationRing
  infer_instance

theorem mem_valuationSubring_iff (F : DVF.{u, v} K) (x : K) :
    x ∈ F.valuation.valuationSubring ↔ F.valuation x <= 1 :=
  Valuation.mem_valuationSubring_iff (v := F.valuation) x

theorem mem_maximalIdeal_iff (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    x ∈ F.maximalIdeal ↔ F.valuation (x : K) < 1 := by
  change
    x ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring ↔
    (F.valuation (x : K) < 1)
  exact Valuation.mem_maximalIdeal_iff (v := F.valuation)

theorem residue_eq_zero_iff (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x = 0 ↔ x ∈ F.maximalIdeal := by
  change
    IsLocalRing.residue F.valuation.valuationSubring x = 0 ↔
    x ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring
  exact IsLocalRing.residue_eq_zero_iff x

theorem residue_ne_zero_iff_isUnit (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x ≠ 0 ↔ IsUnit x := by
  change IsLocalRing.residue F.valuation.valuationSubring x ≠ 0 ↔ IsUnit x
  exact IsLocalRing.residue_ne_zero_iff_isUnit x

theorem residue_surjective (F : DVF.{u, v} K) :
    Function.Surjective F.residueMap :=
  IsLocalRing.residue_surjective (R := F.valuation.valuationSubring)

theorem exists_uniformizer (F : DVF.{u, v} K) :
    Exists (fun pi : F.valuationSubring => F.valuation.IsUniformizer (pi : K)) := by
  change Exists
    (fun pi : F.valuation.valuationSubring => F.valuation.IsUniformizer (pi : K))
  exact Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial F.valuation

theorem uniformizer_mem_maximalIdeal (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∈ F.maximalIdeal := by
  change pi ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring
  exact (Valuation.mem_maximalIdeal_iff (v := F.valuation)).2 hpi.val_lt_one

theorem maximalIdeal_eq_span_uniformizer (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    F.maximalIdeal = Ideal.span (Set.singleton pi) := by
  change IsLocalRing.maximalIdeal F.valuation.valuationSubring =
    Ideal.span (Set.singleton pi)
  exact Valuation.IsUniformizer.is_generator (v := F.valuation) hpi

theorem maximalIdeal_pow_eq_span_uniformizer_pow (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    F.maximalIdeal ^ n = Ideal.span ({pi ^ n} : Set F.valuationSubring) := by
  rw [F.maximalIdeal_eq_span_uniformizer hpi]
  exact Ideal.span_singleton_pow pi n

theorem mem_maximalIdeal_pow_iff_uniformizer_pow_dvd (F : DVF.{u, v} K)
    {pi x : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ F.maximalIdeal ^ n ↔ pi ^ n ∣ x := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n,
    Ideal.mem_span_singleton]

theorem uniformizer_pow_not_mem_maximalIdeal_pow_succ
    (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    pi ^ n ∉ F.maximalIdeal ^ (n + 1) := by
  rw [F.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hpi (n + 1)]
  rintro ⟨a, ha⟩
  have hpi_ne : pi ≠ 0 := by
    intro hzero
    exact hpi.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
  have hpow_ne : pi ^ n ≠ 0 := pow_ne_zero n hpi_ne
  have hcancel : (1 : F.valuationSubring) = pi * a := by
    apply mul_left_cancel₀ hpow_ne
    calc
      pi ^ n * (1 : F.valuationSubring) = pi ^ n := by rw [mul_one]
      _ = pi ^ (n + 1) * a := ha
      _ = (pi ^ n * pi) * a := by rw [pow_succ]
      _ = pi ^ n * (pi * a) := by rw [mul_assoc]
  have hunit : IsUnit pi :=
    isUnit_iff_dvd_one.2 ⟨a, hcancel⟩
  exact hpi.not_isUnit hunit

theorem uniformizer_not_mem_maximalIdeal_sq (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∉ F.maximalIdeal ^ 2 := by
  simpa using F.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi 1

theorem nonzero_ideal_eq_maximalIdeal_pow (F : DVF.{u, v} K)
    (I : Ideal F.valuationSubring) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = F.maximalIdeal ^ n := by
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible F.valuationSubring
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hpi
  refine ⟨n, ?_⟩
  rw [hn]
  rw [← Ideal.span_singleton_pow]
  rw [← hpi.maximalIdeal_eq]

theorem isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
    (F : DVF.{u, v} K) {x : F.valuationSubring}
    (hx : x ∈ F.maximalIdeal) (hx_sq : x ∉ F.maximalIdeal ^ 2) :
    F.valuation.IsUniformizer (x : K) := by
  have hx_ne : x ≠ 0 := by
    intro hzero
    exact hx_sq (by rw [hzero]; exact zero_mem _)
  have hspan_ne : Ideal.span ({x} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hx_bot : x ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self x
    exact hx_ne (by simpa using hx_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({x} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hn⟩
  have hspan_le_max :
      Ideal.span ({x} : Set F.valuationSubring) ≤ F.maximalIdeal := by
    rw [Ideal.span_le]
    intro y hy
    have hyx : y = x := by simpa using hy
    simpa [hyx] using hx
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    have hone : (1 : F.valuationSubring) ∈ F.maximalIdeal := by
      have htop_le :
          (⊤ : Ideal F.valuationSubring) ≤ F.maximalIdeal := by
        simpa [hn, hn_zero] using hspan_le_max
      exact htop_le trivial
    exact
      (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime.one_notMem
        hone
  have hn_lt_two : n < 2 := by
    by_contra hnot
    have htwo_le : 2 ≤ n := Nat.le_of_not_lt hnot
    have hx_span : x ∈ Ideal.span ({x} : Set F.valuationSubring) :=
      Ideal.mem_span_singleton_self x
    have hx_pow : x ∈ F.maximalIdeal ^ n := by
      simpa [hn] using hx_span
    exact hx_sq (Ideal.pow_le_pow_right htwo_le hx_pow)
  have hn_eq_one : n = 1 := by
    cases n with
    | zero => exact (hn_ne_zero rfl).elim
    | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
            exact
              ((not_lt_of_ge
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))
                hn_lt_two).elim
  have hmax :
      F.maximalIdeal = Ideal.span ({x} : Set F.valuationSubring) := by
    simpa [hn_eq_one] using hn.symm
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span (v := F.valuation) hmax

theorem uniformizer_mul_unit_not_mem_maximalIdeal_sq
    (F : DVF.{u, v} K) {pi u : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (hu : IsUnit u) :
    pi * u ∉ F.maximalIdeal ^ 2 := by
  intro hmem
  have hmem' : u * pi ∈ F.maximalIdeal ^ 2 := by
    rw [mul_comm u pi]
    exact hmem
  exact F.uniformizer_not_mem_maximalIdeal_sq hpi
    (((F.maximalIdeal ^ 2).unit_mul_mem_iff_mem hu).1 hmem')

theorem maximalIdeal_ne_bot (F : DVF.{u, v} K) :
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

abbrev maximalIdealPowSuccSubmodule (F : DVF.{u, v} K) (n : ℕ) :
    Submodule F.valuationSubring ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
  Submodule.comap (Submodule.subtype (p := (F.maximalIdeal ^ n : Ideal F.valuationSubring)))
    ((F.maximalIdeal ^ (n + 1) : Ideal F.valuationSubring) :
      Submodule F.valuationSubring F.valuationSubring)

def MaximalIdealPowSuccQuot (F : DVF.{u, v} K) (n : ℕ) : Type u :=
  ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
    F.maximalIdealPowSuccSubmodule n

instance maximalIdealPowSuccQuotAddCommGroup
    (F : DVF.{u, v} K) (n : ℕ) :
    AddCommGroup (F.MaximalIdealPowSuccQuot n) := by
  change AddCommGroup
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n)
  infer_instance

instance maximalIdealPowSuccQuotModule
    (F : DVF.{u, v} K) (n : ℕ) :
    Module F.valuationSubring (F.MaximalIdealPowSuccQuot n) := by
  change Module F.valuationSubring
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n)
  infer_instance

def maximalIdealPowSuccQuotConcreteLinearEquiv
    (F : DVF.{u, v} K) (n : ℕ) :
    F.MaximalIdealPowSuccQuot n ≃ₗ[F.valuationSubring]
      (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n) := by
  change
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n) ≃ₗ[F.valuationSubring]
      (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n)
  exact LinearEquiv.refl F.valuationSubring _

def maximalIdealPowSuccQuotMk (F : DVF.{u, v} K) (n : ℕ) :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) →ₗ[F.valuationSubring]
      F.MaximalIdealPowSuccQuot n := by
  change
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring]
        (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
          F.maximalIdealPowSuccSubmodule n)
  exact Submodule.mkQ (F.maximalIdealPowSuccSubmodule n)

@[simp]
theorem maximalIdealPowSuccQuotConcreteLinearEquiv_mk
    (F : DVF.{u, v} K) (n : ℕ)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotConcreteLinearEquiv n
        (F.maximalIdealPowSuccQuotMk n a) =
      Submodule.Quotient.mk a :=
  rfl

theorem maximalIdealPowSuccQuotMk_surjective
    (F : DVF.{u, v} K) (n : ℕ) :
    Function.Surjective (F.maximalIdealPowSuccQuotMk n) :=
  Submodule.mkQ_surjective (F.maximalIdealPowSuccSubmodule n)

protected theorem MaximalIdealPowSuccQuot.inductionOn
    (F : DVF.{u, v} K) (n : ℕ)
    {motive : F.MaximalIdealPowSuccQuot n → Prop}
    (q : F.MaximalIdealPowSuccQuot n)
    (h : ∀ a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u),
      motive (F.maximalIdealPowSuccQuotMk n a)) :
    motive q := by
  change motive
    (show ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n from q)
  refine Submodule.Quotient.induction_on
    (F.maximalIdealPowSuccSubmodule n) q ?_
  intro a
  exact h a

protected theorem MaximalIdealPowSuccQuot.inductionOn₂
    (F : DVF.{u, v} K) (n : ℕ)
    {motive : F.MaximalIdealPowSuccQuot n →
      F.MaximalIdealPowSuccQuot n → Prop}
    (q r : F.MaximalIdealPowSuccQuot n)
    (h : ∀ a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u),
      motive (F.maximalIdealPowSuccQuotMk n a)
        (F.maximalIdealPowSuccQuotMk n b)) :
    motive q r := by
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun q' ↦ motive q' r) q ?_
  intro a
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun r' ↦ motive (F.maximalIdealPowSuccQuotMk n a) r') r ?_
  intro b
  exact h a b

def maximalIdealPowSuccQuotLift
    (F : DVF.{u, v} K) {P : Sort*} (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) → P)
    (h : ∀ a b, a - b ∈ F.maximalIdealPowSuccSubmodule n →
      f a = f b) :
    F.MaximalIdealPowSuccQuot n → P := by
  change
    ((((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) → P)
  refine Quotient.lift f ?_
  intro a b hab
  have hq :
      (Submodule.Quotient.mk a :
        ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
          F.maximalIdealPowSuccSubmodule n) =
        Submodule.Quotient.mk b :=
    Quotient.sound hab
  exact h a b
    ((Submodule.Quotient.eq (F.maximalIdealPowSuccSubmodule n)).1 hq)

@[simp]
theorem maximalIdealPowSuccQuotLift_mk
    (F : DVF.{u, v} K) {P : Sort*} (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) → P)
    (h : ∀ a b, a - b ∈ F.maximalIdealPowSuccSubmodule n →
      f a = f b)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotLift n f h
        (F.maximalIdealPowSuccQuotMk n a) = f a :=
  rfl

def maximalIdealPowSuccQuotLinearLift
    (F : DVF.{u, v} K) {M : Type*} [AddCommGroup M]
    [Module F.valuationSubring M] (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring] M)
    (h : F.maximalIdealPowSuccSubmodule n ≤ f.ker) :
    F.MaximalIdealPowSuccQuot n →ₗ[F.valuationSubring] M := by
  change
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) →ₗ[F.valuationSubring] M
  exact (F.maximalIdealPowSuccSubmodule n).liftQ f h

@[simp]
theorem maximalIdealPowSuccQuotLinearLift_mk
    (F : DVF.{u, v} K) {M : Type*} [AddCommGroup M]
    [Module F.valuationSubring M] (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring] M)
    (h : F.maximalIdealPowSuccSubmodule n ≤ f.ker)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotLinearLift n f h
        (F.maximalIdealPowSuccQuotMk n a) = f a :=
  rfl

theorem maximalIdealPowSuccQuotMk_eq_zero_iff (F : DVF.{u, v} K) (n : ℕ)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotMk n a = 0 ↔
      (a : F.valuationSubring) ∈ F.maximalIdeal ^ (n + 1) := by
  change (Submodule.Quotient.mk a :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

@[simp]
theorem maximalIdealPowSuccQuotMk_eq_iff
    (F : DVF.{u, v} K) (n : ℕ)
    (a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotMk n a =
        F.maximalIdealPowSuccQuotMk n b ↔
      a - b ∈ F.maximalIdealPowSuccSubmodule n := by
  change (Submodule.Quotient.mk a :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) =
    Submodule.Quotient.mk b ↔ _
  exact Submodule.Quotient.eq (F.maximalIdealPowSuccSubmodule n)

theorem mul_uniformizer_pow_mem_maximalIdeal_pow (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (r : F.valuationSubring) :
    r * pi ^ n ∈ F.maximalIdeal ^ n := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n]
  rw [Ideal.mem_span_singleton]
  exact ⟨r, mul_comm _ _⟩

def maximalIdealPowMulUniformizerPowMap (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.valuationSubring →ₗ[F.valuationSubring]
      ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) where
  toFun r := ⟨r * pi ^ n, F.mul_uniformizer_pow_mem_maximalIdeal_pow hpi n r⟩
  map_add' r s := Subtype.ext (add_mul r s (pi ^ n))
  map_smul' a r := Subtype.ext (mul_assoc a r (pi ^ n))

theorem mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (r : F.valuationSubring) :
    r * pi ^ n ∈ F.maximalIdeal ^ (n + 1) ↔ r ∈ F.maximalIdeal := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi (n + 1),
    F.maximalIdeal_eq_span_uniformizer hpi]
  constructor
  · intro h
    rcases (Ideal.mem_span_singleton.mp h) with ⟨c, hc⟩
    refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
    have hpi_ne : pi ≠ 0 := by
      intro hzero
      exact hpi.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
    have hne : pi ^ n ≠ 0 := pow_ne_zero n hpi_ne
    have hcancel : r * pi ^ n = (pi * c) * pi ^ n := by
      calc
        r * pi ^ n = pi ^ (n + 1) * c := hc
        _ = (pi * c) * pi ^ n := by
          rw [pow_succ']
          ring
    exact mul_right_cancel₀ hne hcancel
  · intro h
    rcases (Ideal.mem_span_singleton.mp h) with ⟨c, hc⟩
    refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [hc]
    rw [pow_succ']
    ring

def maximalIdealPowSuccQuotMulUniformizerPowMap (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.valuationSubring →ₗ[F.valuationSubring] F.MaximalIdealPowSuccQuot n :=
  (F.maximalIdealPowSuccQuotMk n).comp
    (F.maximalIdealPowMulUniformizerPowMap hpi n)

theorem maximalIdealPowSuccQuotMulUniformizerPowMap_ker (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    LinearMap.ker (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n) =
      F.maximalIdeal := by
  ext r
  rw [LinearMap.mem_ker]
  change F.maximalIdealPowSuccQuotMk n
      (F.maximalIdealPowMulUniformizerPowMap hpi n r) = 0 ↔
    r ∈ F.maximalIdeal
  rw [F.maximalIdealPowSuccQuotMk_eq_zero_iff n]
  change r * pi ^ n ∈ F.maximalIdeal ^ (n + 1) ↔ r ∈ F.maximalIdeal
  exact F.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff hpi n r

theorem maximalIdealPowSuccQuotMulUniformizerPowMap_surjective (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    Function.Surjective (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n) := by
  intro x
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun x' ↦
      ∃ a, F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n a = x') x ?_
  intro a
  have ha_span : (a : F.valuationSubring) ∈
      Ideal.span ({pi ^ n} : Set F.valuationSubring) := by
    simpa [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n] using a.2
  rcases (Ideal.mem_span_singleton.mp ha_span) with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  change F.maximalIdealPowSuccQuotMk n
      (F.maximalIdealPowMulUniformizerPowMap hpi n r) =
    F.maximalIdealPowSuccQuotMk n a
  have hrep : F.maximalIdealPowMulUniformizerPowMap hpi n r = a := by
    ext
    simp [maximalIdealPowMulUniformizerPowMap, hr, mul_comm]
  rw [hrep]

noncomputable def residueLinearEquivMaximalIdealPowSuccQuotOfUniformizer
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.residueField ≃ₗ[F.valuationSubring] F.MaximalIdealPowSuccQuot n :=
  (Submodule.quotEquivOfEq (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
      (LinearMap.ker (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n))
      (F.maximalIdealPowSuccQuotMulUniformizerPowMap_ker hpi n).symm).trans
    ((F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n).quotKerEquivOfSurjective
      (F.maximalIdealPowSuccQuotMulUniformizerPowMap_surjective hpi n))

noncomputable def residueAddEquivMaximalIdealPowSuccQuotOfUniformizer
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.residueField ≃+ F.MaximalIdealPowSuccQuot n :=
  (F.residueLinearEquivMaximalIdealPowSuccQuotOfUniformizer hpi n).toAddEquiv

@[simp] theorem residueAddEquivMaximalIdealPowSuccQuotOfUniformizer_residue
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ)
    (r : F.valuationSubring) :
    F.residueAddEquivMaximalIdealPowSuccQuotOfUniformizer hpi n
        (F.residueMap r) =
      F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n r := by
  let f := F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n
  let hker :
      (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring) =
        LinearMap.ker f :=
    (F.maximalIdealPowSuccQuotMulUniformizerPowMap_ker hpi n).symm
  change (Submodule.quotEquivOfEq
        (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
        (LinearMap.ker f) hker).trans
      (f.quotKerEquivOfSurjective
        (F.maximalIdealPowSuccQuotMulUniformizerPowMap_surjective hpi n))
      (Submodule.Quotient.mk r) = f r
  rw [LinearEquiv.trans_apply]
  have hquot :
      Submodule.quotEquivOfEq
          (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
          (LinearMap.ker f) hker (Submodule.Quotient.mk r) =
        (Submodule.Quotient.mk r :
          F.valuationSubring ⧸ LinearMap.ker f) := by
    exact Submodule.quotEquivOfEq_mk
      (p := (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring))
      (p' := LinearMap.ker f) hker r
  rw [hquot]
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk]

end DVF
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort046
