import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M022

noncomputable section
namespace Subq
open CategoryTheory AlgebraicGeometry Limits

theorem descend_dense {X Y Z U : Scheme} [Y.IsSeparated] (p : Z ⟶ X)
    [Flat p] [Surjective p] [QuasiCompact p] (f : Z ⟶ Y)
    (i : U ⟶ X) [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    (r : U ⟶ Y) (h : pullback.fst p i ≫ f = pullback.snd p i ≫ r) :
    ∃ v : X ⟶ Y, p ≫ v = f := by
  let a := pullback.fst p p
  let b := pullback.snd p p
  let t := a ≫ p
  let u := pullback.fst t i
  let z := pullback.snd t i
  have same (c : pullback p p ⟶ Z) (hc : c ≫ p = t) : u ≫ c ≫ f = z ≫ r := by
    have eq : (u ≫ c) ≫ p = z ≫ i := by
      rw [Category.assoc, hc]
      exact pullback.condition
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc] using
      congrArg (pullback.lift (u ≫ c) z eq ≫ ·) h
  have he : a ≫ f = b ≫ f :=
    ext_of_isSchemeTheoreticallyDominant u ((same a rfl).trans (same b pullback.condition.symm).symm)
  have desc : ∀ {T : Scheme} (l k : T ⟶ Z), l ≫ p = k ≫ p → l ≫ f = k ≫ f := by
    intro T l k hk
    simpa only [a, b, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (pullback.lift l k hk ≫ ·) he
  exact ⟨_, EffectiveEpi.fac p f desc⟩

theorem descend_generic {X Y Z P : Scheme} [Y.IsSeparated] [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Z]
    (p : Z ⟶ X) [Flat p] [Surjective p] [QuasiCompact p] (f : Z ⟶ Y)
    (u : X.PartialMap Y) (x : P ⟶ Z) [IsDominant x]
    (z : P ⟶ u.domain.toScheme) (hz : z ≫ u.domain.ι = x ≫ p) (he : z ≫ u.hom = x ≫ f) :
    ∃ v : X ⟶ Y, p ≫ v = f := by
  have := Opens.isDominant_ι u.dense_domain
  have := IsSchemeTheoreticallyDominant.of_isDominant u.domain.ι
  refine descend_dense p f u.domain.ι u.hom ?_
  let j := pullback.lift x z hz.symm
  have : IsDominant (j ≫ pullback.fst p u.domain.ι) := by
    rw [show j ≫ pullback.fst p u.domain.ι = x from pullback.lift_fst ..]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion j (pullback.fst p u.domain.ι)
  have : IsReduced (pullback p u.domain.ι) := isReduced_of_isOpenImmersion (pullback.fst p u.domain.ι)
  apply ext_of_isDominant j
  simp only [j, pullback.lift_fst_assoc, pullback.lift_snd_assoc, he]

end Subq
end
