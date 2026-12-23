import Mathlib

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/BSD/RADCOM/ShortBridge.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
namespace RelationTorsion

theorem scaled_iff {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Fintype ι] (p : ι → M) :
    (∀ v : ι → R, (∃ c : R, c ≠ 0 ∧ c • (∑ i, v i • p i) = 0) → v = 0) ↔
      LinearIndependent R p := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h v hv i
    exact congrFun (h v ⟨1, one_ne_zero, by rw [hv, smul_zero]⟩) i
  · rintro h v ⟨c, hc, e⟩
    simp only [Finset.smul_sum, smul_smul] at e
    funext i
    exact (mul_eq_zero.mp (h (fun j => c * v j) e i)).resolve_left hc

end RelationTorsion

theorem Conjectures.Goldbach.BsdClosureRadcomTorsionIndep : (by classical exact ∀ {G ι : Type*} [AddCommGroup G] [Fintype ι] (p : ι → G), (∀ v : ι → ℤ, IsOfFinAddOrder (∑ i, v i • p i) → v = 0) ↔ LinearIndependent ℤ p) := by
  intro G ι _ _ p
  simp only [isOfFinAddOrder_iff_zsmul_eq_zero]
  exact RelationTorsion.scaled_iff p
