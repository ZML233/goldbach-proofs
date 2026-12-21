import Mathlib

theorem Conjectures.Bsd.SplitTateShafarevichZsmulMem : (by classical exact ∀ {K : Type} [Field K] {V : Type} (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)] (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) (m : ℤ) (x : ↑(continuousCohomology n A).toModuleCat), x ∈ ContinuousCohomology.tateShafarevich f A n → m • x ∈ ContinuousCohomology.tateShafarevich f A n) := by
  classical
  intro K _ V f _ _ A n m x hx
  exact zsmul_mem hx m
