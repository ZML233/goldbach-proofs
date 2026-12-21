import Mathlib



theorem Conjectures.Bsd.RankOfIndependentRational : (by
  classical
  exact
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ) (P : Fin m → E.Point),
      (∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
      (m : Cardinal) ≤ Module.rank ℤ E.Point) := by
  intro E _ m P hp
  have hi : LinearIndependent ℤ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro v hv i
    have ho : IsOfFinAddOrder (∑ j, v j • P j) := by
      rw [hv]
      simp
    exact congrFun (hp v ho) i
  simpa using hi.cardinal_le_rank
