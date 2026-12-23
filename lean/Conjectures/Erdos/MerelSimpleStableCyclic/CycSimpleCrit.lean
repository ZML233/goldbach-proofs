import Conjectures.Erdos.MerelSimpleStableCyclic.CycSimpleSub

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable [Algebra K ℂ] (A : AbelianVariety K)

theorem point_div_criterion [NumberField K] [Algebra (AlgebraicClosure K) ℂ]
    [IsScalarTower K (AlgebraicClosure K) ℂ]
    (H : let B := changeField A (AlgebraicClosure K)
         ∀ w : B.toOver ⟶ B.toOver, IsMonHom w → w = 1 ∨
           Function.Surjective (fun x : CP B => (Additive.ofMul (Additive.toMul x ≫ w) : CP B))) :
    PointDiv A := by
  intro e he hne
  let L := AlgebraicClosure K
  let B := changeField A L
  let b := pointEquiv A L
  let e' := b.toAddMonoidHom.comp (e.comp b.symm.toAddMonoidHom)
  have trans (x : CP A) : e' (b x) = b (e x) := by
    change b (e (b.symm (b x))) = _
    rw [b.symm_apply_apply]
  have acts : Equivariant B e' := by
    intro σ y
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [trans, ← pointEquiv_smul, ← pointEquiv_smul, trans, he _ (fixes_alg σ)]
  obtain ⟨w, hw, ew⟩ := geometric_hom e' acts
  have eq (x : CP A) : (Additive.ofMul (Additive.toMul (b x) ≫ w) : CP B) = b (e x) :=
    (congrArg Additive.ofMul (ew (b x))).trans (trans x)
  rcases H w (preserves_mon hw) with hw0 | hs
  · exfalso
    apply hne
    ext x
    apply b.injective
    rw [← eq, hw0, comp_one]
    exact (map_zero b).symm
  · intro y
    obtain ⟨z,hz⟩ := hs (b y)
    obtain ⟨x, rfl⟩ := b.surjective z
    exact ⟨x, b.injective ((eq x).symm.trans hz)⟩

end Cyc
end
