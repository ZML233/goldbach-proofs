import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Choose

theorem Conjectures.CenterManuscripts.FieldSubringBijection : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (A D : Subring K) (P : Finset K) (c : K), c ≠ 0 → (∀ x, x ∈ A ↔ ∃ r ∈ P, ∃ y ∈ D, x = r+c*y) → (∀ r ∈ P, ∀ s ∈ P, ∀ y ∈ D, ∀ z ∈ D, r+c*y = s+c*z → r = s) → ∀ (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)), Set.BijOn (fun p : (Fin n → K) × (Fin n → K) => fun i => p.1 i + c*p.2 i) {p | (∀ i, p.1 i ∈ P) ∧ (∀ i, p.2 i ∈ D) ∧ ∀ f ∈ F, MvPolynomial.eval (fun i => p.1 i+c*p.2 i) f = 0} {x | (∀ i, x i ∈ A) ∧ ∀ f ∈ F, MvPolynomial.eval x f = 0}) := by
  intro K _ _ A D P c hc cover unique n F
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ⟨fun i => (cover _).mpr ⟨p.1 i, hp.1 i, p.2 i, hp.2.1 i, rfl⟩, hp.2.2⟩
  · intro p hp q hq h
    have hr : ∀ i, p.1 i = q.1 i := fun i =>
      unique _ (hp.1 i) _ (hq.1 i) _ (hp.2.1 i) _ (hq.2.1 i) (congrFun h i)
    refine Prod.ext (funext hr) (funext fun i => ?_)
    have hi : p.1 i + c * p.2 i = q.1 i + c * q.2 i := congrFun h i
    rw [hr i] at hi
    exact mul_left_cancel₀ hc (add_left_cancel hi)
  · intro x hx
    have decomp : ∀ i, ∃ r ∈ P, ∃ y ∈ D, x i = r + c * y :=
      fun i => (cover _).mp (hx.1 i)
    choose r hr y hy he using decomp
    have e : (fun i => r i + c * y i) = x := (funext he).symm
    refine ⟨(r, y), ⟨hr, hy, ?_⟩, e⟩
    change ∀ f ∈ F, MvPolynomial.eval (fun i => r i + c * y i) f = 0
    rw [e]
    exact hx.2
