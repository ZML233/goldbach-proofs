import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finsupp.Multiset
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases

/- Statement from Taoyu Zhu, Hilbert Tenth Problem in Two Variables over
   the Rationals, Lemma 2.1. Independent proof. -/
open Primrec

theorem Conjectures.CenterManuscripts.PlaneCoefficientCollection : (by
  classical
  exact let L := List ((ℤ × ℕ) × List ℕ); let P := fun l : L => (l.map (fun t => (MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / ((t.1.2 : ℚ) + 1)) : MvPolynomial ℕ ℚ))).sum; let K := AlgebraicClosure ℚ; let Row := (ℕ × ℕ) × L; let B := fun (x : ℕ → K) (l : List Row) => (l.map (fun t => (MvPolynomial.monomial (Finsupp.single 0 t.1.1 + Finsupp.single 1 t.1.2) (MvPolynomial.aeval x (P t.2)) : MvPolynomial (Fin 2) K))).sum; ∃ g : List Row → List L, Primrec g ∧ ∀ x l, ((∀ h ∈ g l, MvPolynomial.aeval x (P h) = 0) ↔ B x l = 0)) := by
  classical
  intro L P K Row B
  let collect := fun (l : List Row) (k : ℕ × ℕ) =>
    l.flatMap fun t => if t.1 = k then t.2 else []
  have recCollect : Primrec₂ collect := by
    change Primrec fun z : List Row × (ℕ × ℕ) => collect z.1 z.2
    exact list_flatMap (g := fun (z : List Row × (ℕ × ℕ)) (t : Row) => if t.1 = z.2 then t.2 else []) fst
      (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
        (snd.comp snd) (const [])).to₂
  refine ⟨fun l => l.map (fun t => collect l t.1), ?_, ?_⟩
  · exact list_map Primrec.id (g := fun l (t : Row) => collect l t.1)
      (recCollect.comp fst (fst.comp snd)).to₂
  intro x l
  let key := fun k : ℕ × ℕ =>
    (Finsupp.single 0 k.1 + Finsupp.single 1 k.2 : Fin 2 →₀ ℕ)
  have inj : Function.Injective key := by
    have left : Function.LeftInverse (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) key := by
      intro k
      simp [key]
    exact left.injective
  have app (u v : List ((ℤ × ℕ) × List ℕ)) : P (u ++ v) = P u + P v := by simp [P]
  have coeff (k : ℕ × ℕ) (s : List Row) :
      (B x s).coeff (key k) = MvPolynomial.aeval x (P (collect s k)) := by
    induction s with
    | nil => simp [B, collect, P]
    | cons t s ih =>
      change (MvPolynomial.monomial (key t.1) (MvPolynomial.aeval x (P t.2)) +
        B x s).coeff (key k) =
        MvPolynomial.aeval x (P ((if t.1 = k then t.2 else [] : List ((ℤ × ℕ) × List ℕ)) ++ collect s k))
      by_cases ht : t.1 = k
      · simp [MvPolynomial.coeff_monomial, ht, ih, app]
      · simp [MvPolynomial.coeff_monomial, inj.eq_iff, ht, ih]
  constructor
  · intro hz
    apply MvPolynomial.ext
    intro m
    let k := (m 0, m 1)
    have hmk : key k = m := by
      ext i
      fin_cases i <;> simp [key, k]
    rw [← hmk, coeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases occurs : ∃ t ∈ l, t.1 = k
    · obtain ⟨t, ht, htk⟩ := occurs
      exact hz _ (List.mem_map.mpr ⟨t, ht, by rw [htk]⟩)
    · have empty : collect l k = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro t ht
        exact ite_eq_right (fun heq => occurs ⟨t, ht, heq⟩)
      simp [empty, P]
  · intro hz u hu
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
    rw [← coeff, hz]
    simp
