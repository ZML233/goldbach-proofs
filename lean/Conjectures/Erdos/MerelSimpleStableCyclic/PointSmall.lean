import Conjectures.Erdos.MerelSimpleStableCyclic.MoreDefs
import Conjectures.Goldbach.Ogp15Cyclic.CycScalar

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open scoped Classical

-- Adapt the single-endomorphism descent in CycScalar's point_scalar_of_closure
-- to a family, with a common choice of the geometric point for specialization.
theorem point_small_of_closure {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Algebra (AlgebraicClosure K) ℂ] [IsScalarTower K (AlgebraicClosure K) ℂ]
    (A : AbelianVariety K) (h : GeoSmall A) : PointSmall A := by
  intro e he hind
  let L := AlgebraicClosure K
  let b := pointEquiv A L
  have lift (i : Fin (2 * A.dim)) :
      ∃ w : (changeField A L).toOver ⟶ (changeField A L).toOver,
        ∃ hw : Preserves (A := changeField A L) w,
          ∀ x : CP A, onFiber A w hw _ (overC K L) x = e i x := by
    let g := b.toAddMonoidHom.comp ((e i).comp b.symm.toAddMonoidHom)
    have trans (x : CP A) : g (b x) = b (e i x) := by
      change b (e i (b.symm (b x))) = _
      rw [b.symm_apply_apply]
    have acts : Equivariant (changeField A L) g := by
      intro σ y
      obtain ⟨x, rfl⟩ := b.surjective y
      rw [trans, ← pointEquiv_smul, ← pointEquiv_smul, trans, he i _ (fixes_alg σ)]
    obtain ⟨w, hw, ew⟩ := geometric_hom g acts
    refine ⟨w, hw, fun x ↦ ?_⟩
    apply b.injective
    rw [← trans]
    apply Additive.toMul.injective
    exact (lift_fiber A w hw (overC K L) x).trans (ew (b x))
  choose w hw hpoint using lift
  apply h (fun i ↦ onFiber A (w i) (hw i)) (fun i ↦ onFiber_natural A (w i) (hw i))
  intro c hc
  apply hind c
  intro x
  have hs := hc _ (overC K L) x
  simp only [hpoint] at hs
  exact hs

theorem point_small {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (A : AbelianVariety K) (h : GeoSmall A) : PointSmall A := by
  let j : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact point_small_of_closure A h

end Cyc
end
