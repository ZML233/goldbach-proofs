import Conjectures.Goldbach.Ogp15Cyclic.CycBase

/- Uses the point functor and action on points from Lib.Abelian.Points,
   lsernau/abc-lean, Anthropic, PBC (Apache-2.0), revision 6b1a33c1a329. -/
namespace RealCyclic

theorem descend_normal {K L C : Type} [Field K] [Field L] [Field C]
    [Algebra K L] [Normal K L] [Algebra K C] [IsAlgClosed C]
    (A : AbelianVariety K) {B : ℕ}
    (bound : ∀ P : A.points (algebraMap K C), IsOfFinAddOrder P →
      (∀ σ : Gal(C/K), ∃ n : ℤ, σ • P = n • P) → addOrderOf P ≤ B)
    (P : A.points (algebraMap K L)) (hp : IsOfFinAddOrder P)
    (hstable : ∀ σ : Gal(L/K), ∃ n : ℤ, σ • P = n • P) : addOrderOf P ≤ B := by
  let f : L →ₐ[K] C := IsAlgClosed.lift
  let : Algebra L C := f.toRingHom.toAlgebra
  let : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hinj := A.mapPoints_injective f
  rw [← addOrderOf_injective (A.mapPoints f) hinj P]
  refine bound _ (hinj.isOfFinAddOrder_iff.mpr hp) fun σ => ?_
  let τ := σ.restrictNormal L
  obtain ⟨n, hn⟩ := hstable τ
  have comm : σ.toAlgHom.comp f = f.comp τ.toAlgHom :=
    AlgHom.ext fun x => (σ.restrictNormal_commutes L x).symm
  refine ⟨n, ?_⟩
  change A.mapPoints σ.toAlgHom (A.mapPoints f P) = n • A.mapPoints f P
  change A.mapPoints τ.toAlgHom P = n • P at hn
  rw [A.mapPoints_mapPoints, comm, ← A.mapPoints_mapPoints, hn, map_zsmul]

theorem descend {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (A : AbelianVariety K) {B : ℕ}
    (bound : ∀ P : A.points (algebraMap K ℂ), IsOfFinAddOrder P →
      (∀ σ : Gal(ℂ/K), ∃ n : ℤ, σ • P = n • P) → addOrderOf P ≤ B)
    (P : A.points (algebraMap K (AlgebraicClosure K))) (hp : IsOfFinAddOrder P)
    (hstable : ∀ σ : Gal(AlgebraicClosure K/K), ∃ n : ℤ, σ • P = n • P) : addOrderOf P ≤ B :=
  descend_normal A bound P hp hstable

end RealCyclic
