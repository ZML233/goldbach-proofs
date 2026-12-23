import Mathlib
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision.AbsIrred

open Conjectures.CenterManuscripts.PlaneAbsoluteAux

theorem Conjectures.CenterManuscripts.PlaneAbsoluteDecision : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)))) := by
  classical
  intro poly
  have hdom : ∀ l : BivList, (absIrredPart l).Dom := fun l => by
    rcases absIrredPart_spec l with ⟨_, hb, _⟩
    exact Part.dom_iff_mem.2 ⟨_, hb⟩
  let f : List (ℤ × ℕ × ℕ) → Bool := fun l => (absIrredPart l).get (hdom l)
  have hf_comp : Computable f := by
    change Partrec (fun l => Part.some (f l))
    refine partrec_absIrredPart.of_eq ?_
    intro l
    exact Part.eq_some_iff.2 (Part.get_mem (hdom l))
  refine ⟨f, hf_comp, ?_⟩
  intro l
  have hmap_eq : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l) =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l) := by
    unfold polyQ
    rw [MvPolynomial.map_map]
    congr 1
  rcases absIrredPart_spec l with ⟨b, hb_mem, hb_iff⟩
  have hfb : f l = b := Part.mem_unique (Part.get_mem (hdom l)) hb_mem
  rw [hfb, ← hmap_eq]
  exact hb_iff
