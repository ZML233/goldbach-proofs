import Mathlib
import Conjectures.CenterManuscripts.SystemRootVerification
import Conjectures.CenterManuscripts.GeometricFiniteSystem

/- For the coefficient systems in Taoyu Zhu, Hilbert Tenth Problem in Two
   Variables over the Rationals, Lemma 2.1. The two certificate predicates and
   the finite-system Nullstellensatz are imported from the community library. -/
namespace SystemDecision

/-- Search both kinds of finite certificate at the same index.  An invalid
    code denotes the default certificate, which still has to pass its test. -/
theorem byCertificates {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    [Inhabited B] [Inhabited C] (yes : A → B → Prop) (no : A → C → Prop)
    (hy : PrimrecRel yes) (hn : PrimrecRel no) (Q : A → Prop)
    (pos : ∀ a, (∃ b, yes a b) ↔ Q a) (neg : ∀ a, (∃ c, no a c) ↔ ¬ Q a) :
    ∃ f : A → Bool, Computable f ∧ ∀ a, f a = true ↔ Q a := by
  classical
  let readB := fun n => (Encodable.decode (α := B) n).getD default
  let readC := fun n => (Encodable.decode (α := C) n).getD default
  have hb : Primrec readB := Primrec.option_getD_default.comp Primrec.decode
  have hc : Primrec readC := Primrec.option_getD_default.comp Primrec.decode
  let test := fun a n => yes a (readB n) ∨ no a (readC n)
  have ht : PrimrecRel test :=
    (hy.comp Primrec.fst (hb.comp Primrec.snd)).or (hn.comp Primrec.fst (hc.comp Primrec.snd))
  have total (a : A) : ∃ n, test a n := by
    by_cases h : Q a
    · obtain ⟨b, h'⟩ := (pos a).mpr h
      exact ⟨Encodable.encode b, Or.inl (by simpa [readB] using h')⟩
    · obtain ⟨c, h'⟩ := (neg a).mpr h
      exact ⟨Encodable.encode c, Or.inr (by simpa [readC] using h')⟩
  have search : Computable (fun a => Nat.find (total a)) :=
    Computable.find (P := test) (PrimrecPred.computablePred ht) total
  refine ⟨fun a => decide (yes a (readB (Nat.find (total a)))), ?_, ?_⟩
  · exact hy.decide.to_comp.comp Computable.id (hb.to_comp.comp search)
  intro a
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => (pos a).mp ⟨_, h⟩
  · intro h
    exact (Nat.find_spec (total a)).resolve_right fun bad => (neg a).mp ⟨_, bad⟩ h

end SystemDecision

theorem Conjectures.CenterManuscripts.SystemAlgebraicDecision : (by
  classical
  exact let L := List ((ℤ × ℕ) × List ℕ); let P := fun l : L => (l.map (fun t => (MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / ((t.1.2 : ℚ) + 1)) : MvPolynomial ℕ ℚ))).sum; ∃ f : List L → Bool, Computable f ∧ ∀ s, (f s = true ↔ (∃ x : ℕ → AlgebraicClosure ℚ, ∀ l ∈ s, MvPolynomial.aeval x (P l) = 0))) := by
  classical
  intro L P
  let I := fun s : List L => Ideal.span ((s.map P).toFinset : Set (MvPolynomial ℕ ℚ))
  let U := fun l => MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℚ)) (P l)
  let root := fun (s : List L) (a : L × List L × List L) =>
    0 < (U a.1).natDegree ∧ ∀ l ∈ s, ∃ d ∈ a.2.2,
      MvPolynomial.aeval (fun i => U (a.2.1.getD i [])) (P l) = U a.1 * U d
  let unitTest := fun (s : List L) (w : List (L × L)) =>
    (w.map (fun t => P t.1 * P t.2)).sum = 1 ∧ ∀ t ∈ w, ∃ l ∈ s, P t.2 = P l
  have hr : PrimrecRel root ∧ ∀ s, (∃ a, root s a) ↔ I s ≠ ⊤ :=
    Conjectures.CenterManuscripts.SystemRootVerification
  have hu : PrimrecRel unitTest ∧ ∀ s, (∃ w, unitTest s w) ↔ I s = ⊤ :=
    ⟨SystemOps.unitP, SystemOps.unitOk⟩
  have proper (s : List L) : I s ≠ ⊤ ↔
      ∃ x : ℕ → AlgebraicClosure ℚ, ∀ l ∈ s, MvPolynomial.aeval x (P l) = 0 := by
    unfold I
    rw [Conjectures.CenterManuscripts.GeometricFiniteSystem]
    simp
  obtain ⟨f, hf, h⟩ := SystemDecision.byCertificates root unitTest hr.1 hu.1
    (fun s => I s ≠ ⊤) hr.2 (fun s => (hu.2 s).trans not_not.symm)
  exact ⟨f, hf, fun s => (h s).trans (proper s)⟩
