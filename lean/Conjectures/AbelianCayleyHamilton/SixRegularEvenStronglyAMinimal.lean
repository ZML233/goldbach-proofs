import Mathlib
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Assembly

theorem Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    Even (Fintype.card A) → IsValidCayleyGen S 3 →
    (∀ s ∈ S, s + s ≠ 0) →
    (∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a) →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3) := by
  intro _ _ A _ _ _ S order hv ht witness
  obtain ⟨a,ha,hq,hi⟩ := witness
  exact WideCase.LiftSix.complete S order hv.2 ht ha hq hi
