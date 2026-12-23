import Mathlib

theorem Conjectures.CenterManuscripts.QuadReconstructEdge : (by
  classical
  exact ∀ u v z w F G P d : ℤ, d ≠ 0 → d*F=u^2*P-z^2 → d*G=v^2*P-w^2 → u*w+v*z=d → d^2*(F*G+P)=(u*v*P+z*w)^2) := by
  intro u v z w F G P d _ hf hg hd
  calc
    d^2 * (F*G + P) = (d*F)*(d*G) + d^2*P := by ring
    _ = (u*v*P + z*w)^2 := by rw [hf, hg, ← hd]; ring
