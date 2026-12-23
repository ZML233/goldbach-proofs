import Mathlib

import Conjectures.CenterManuscripts.HilbertConjugateSingularity
import Conjectures.CenterManuscripts.SparseSingularEnumeration

theorem Conjectures.CenterManuscripts.PlaneSplitPointTable : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); ∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, Irreducible (q l) → ¬ absq l → ∃ v ∈ f l, v.Nodup ∧ ∀ u, (u ∈ v ↔ u ∈ Z l)) := by
  intro poly Z absq q
  obtain ⟨s, hs, spec⟩ := Conjectures.CenterManuscripts.SparseSingularEnumeration
  refine ⟨s, hs, ?_⟩
  intro l hq hsplit
  obtain ⟨w, hw, nd, test⟩ := spec l hq
  refine ⟨w, hw, nd, ?_⟩
  intro u
  rw [test]
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
  have red : ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (q l)) := by
    unfold q
    rw [MvPolynomial.map_map]
    have e : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AlgebraicClosure ℚ) := by ext; simp
    rw [e]
    exact hsplit
  have ev : MvPolynomial.eval ![u.1,u.2] (q l) = 0 := by
    unfold q
    rw [MvPolynomial.eval_map]
    exact h
  have dh := Conjectures.CenterManuscripts.HilbertConjugateSingularity
    (q l) hq red ![u.1,u.2] ev i
  unfold q at dh
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map] at dh
  exact dh
