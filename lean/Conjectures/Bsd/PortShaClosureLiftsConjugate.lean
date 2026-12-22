import Mathlib

/- Ported from openai/math (Apache-2.0), lean/OAI/NumberTheory/ShaCohomology.lean, lemma conjugate.
   Copyright the OpenAI math authors; licensed under the Apache License, Version 2.0.
   Changes: inlined into a single theorem with explicit binders. -/
theorem Conjectures.Bsd.PortShaClosureLiftsConjugate : (
by
  classical
  exact ∀ (K M : Type) [Field K] [Field M] (i j : AlgebraicClosure K →+* AlgebraicClosure M),
    (∀ x : K, i (algebraMap K (AlgebraicClosure K) x) = j (algebraMap K (AlgebraicClosure K) x)) →
    ∃ τ : Field.absoluteGaloisGroup K, ∀ x, i (τ.toAlgHom x) = j x) := by
  intro K M _ _ i j h
  let := i.toAlgebra
  let := (i.comp (algebraMap K _)).toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩
