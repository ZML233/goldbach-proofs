import Mathlib

theorem Conjectures.CenterManuscripts.SparsePlaneDerivatives : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∀ i : Fin 2, ∃ d : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Primrec d ∧ ∀ l, poly (d l) = MvPolynomial.pderiv i (poly l)) := by
  classical
  intro poly i
  fin_cases i
  · change ∃ d : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Primrec d ∧ ∀ l, poly (d l) = MvPolynomial.pderiv 0 (poly l)
    refine ⟨fun l => l.flatMap (fun t => (List.range t.2.1).map fun _ => (t.1,t.2.1-1,t.2.2)),?_,?_⟩
    · apply Primrec.list_flatMap Primrec.id
      apply Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.pair (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 1)) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    · intro l
      induction l with
      | nil => simp [poly]
      | cons t l ih =>
        simp [poly,List.map_const',Derivation.leibniz,Derivation.leibniz_pow,MvPolynomial.pderiv_X_of_ne,nsmul_eq_mul,smul_eq_mul] at ih ⊢
        rw [ih]
        ring
  · change ∃ d : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Primrec d ∧ ∀ l, poly (d l) = MvPolynomial.pderiv 1 (poly l)
    refine ⟨fun l => l.flatMap (fun t => (List.range t.2.2).map fun _ => (t.1,t.2.1,t.2.2-1)),?_,?_⟩
    · apply Primrec.list_flatMap Primrec.id
      apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 1)))
    · intro l
      induction l with
      | nil => simp [poly]
      | cons t l ih =>
        simp [poly,List.map_const',Derivation.leibniz,Derivation.leibniz_pow,MvPolynomial.pderiv_X_of_ne,nsmul_eq_mul,smul_eq_mul] at ih ⊢
        rw [ih]
        ring
