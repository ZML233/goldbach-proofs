import Conjectures.Goldbach.Ogp15Cyclic.CycField

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (A : AbelianVariety K) {Y Z : Over (Spec (.of K))}

def onFiber (w : (changeField A F).toOver ⟶ (changeField A F).toOver)
    (hw : Preserves (A := changeField A F) w) (Y : Over (Spec (.of K)))
    (h : Y ⟶ specOver (algebraMap K F)) :
    Additive (Y ⟶ A.toOver) →+ Additive (Y ⟶ A.toOver) :=
  let b := baseEquiv A h
  let t : Additive (view h ⟶ (changeField A F).toOver) →+
      Additive (view h ⟶ (changeField A F).toOver) :=
    AddMonoidHom.mk' (fun z ↦ Additive.ofMul (z.toMul ≫ w))
      (fun x y ↦ congrArg Additive.ofMul (hw _ x.toMul y.toMul))
  b.symm.toAddMonoidHom.comp (t.comp b.toAddMonoidHom)

theorem lift_fiber (w : (changeField A F).toOver ⟶ (changeField A F).toOver)
    (hw : Preserves (A := changeField A F) w) (h : Y ⟶ specOver (algebraMap K F))
    (x : Additive (Y ⟶ A.toOver)) :
    up A h (onFiber A w hw Y h x).toMul = up A h x.toMul ≫ w :=
  up_down A h _

theorem onFiber_natural (w : (changeField A F).toOver ⟶ (changeField A F).toOver)
    (hw : Preserves (A := changeField A F) w)
    (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (h : Z ⟶ specOver (algebraMap K F))
    (x : Z ⟶ A.toOver) :
    Additive.ofMul (f ≫ (onFiber A w hw Z h (.ofMul x)).toMul) =
      onFiber A w hw Y (f ≫ h) (.ofMul (f ≫ x)) := by
  let f' : view (f ≫ h) ⟶ view h := Over.homMk f.left rfl
  apply (baseEquiv A (f ≫ h)).injective
  apply Additive.toMul.injective
  change up A (f ≫ h) (f ≫ _) = up A (f ≫ h) (onFiber A w hw Y (f ≫ h) _).toMul
  rw [up_comp A h _ f f' rfl, lift_fiber, lift_fiber]
  exact (Category.assoc ..).symm.trans
    (congrArg (· ≫ w) (up_comp A h _ f f' rfl x).symm)

variable [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]

def overC (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    [Algebra F ℂ] [IsScalarTower K F ℂ] :
    specOver (algebraMap K ℂ) ⟶ specOver (algebraMap K F) :=
  Over.homMk (proj F ℂ) (by
    change Spec.map (CommRingCat.ofHom (algebraMap F ℂ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K F)) = Spec.map (CommRingCat.ofHom (algebraMap K ℂ))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

abbrev pointEquiv (F : Type) [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] :
    CP A ≃+ CP (changeField A F) := baseEquiv A (overC K F)

def autSpec (K : Type) [Field K] [Algebra K ℂ] (σ : Gal(ℂ/K)) :
    specOver (algebraMap K ℂ) ⟶ specOver (algebraMap K ℂ) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (by
    simp only [specOver, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : K →+* ℂ ↦ Spec.map (CommRingCat.ofHom f))
      σ.toAlgHom.comp_algebraMap)

theorem pointEquiv_smul (σ : Gal(ℂ/F)) (x : CP A) :
    pointEquiv A F (σ.restrictScalars K • x) = σ • pointEquiv A F x :=
  congrArg Additive.ofMul (up_comp A (overC K F) (overC K F)
    (autSpec K (σ.restrictScalars K)) (autSpec F σ) rfl (Additive.toMul x))

theorem fixes_alg [IsAlgClosed F] (σ : Gal(ℂ/F)) (x : ℂ) (hx : IsAlgebraic K x) :
    σ.restrictScalars K x = x := by
  have hm : x ∈ algebraicClosure F ℂ := mem_algebraicClosure_iff.mpr (hx.tower_top F)
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff F ℂ).mpr inferInstance] at hm
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hm
  exact σ.commutes a

theorem point_scalar_of_closure [Algebra (AlgebraicClosure K) ℂ]
    [IsScalarTower K (AlgebraicClosure K) ℂ] [NumberField K] (h : GeoScalar A) :
    PointScalar A := by
  intro e he
  let L := AlgebraicClosure K
  let b := pointEquiv A L
  let e' := b.toAddMonoidHom.comp (e.comp b.symm.toAddMonoidHom)
  have trans (x : CP A) : e' (b x) = b (e x) := by
    change b (e (b.symm (b x))) = _
    rw [b.symm_apply_apply]
  have acts : Equivariant (changeField A L) e' := by
    intro σ y
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [trans, ← pointEquiv_smul, ← pointEquiv_smul, trans, he _ (fixes_alg σ)]
  obtain ⟨w, hw, ew⟩ := geometric_hom e' acts
  obtain ⟨m, hm⟩ := h (onFiber A w hw) (onFiber_natural A w hw)
  refine ⟨m, fun x ↦ ?_⟩
  have step : onFiber A w hw _ (overC K L) x = e x := by
    apply b.injective
    rw [← trans]
    apply Additive.toMul.injective
    exact (lift_fiber A w hw (overC K L) x).trans (ew (b x))
  exact step.symm.trans (hm _ (overC K L) x)

theorem point_scalar [NumberField K] (h : GeoScalar A) : PointScalar A := by
  let j : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact point_scalar_of_closure A h

end Cyc
end
