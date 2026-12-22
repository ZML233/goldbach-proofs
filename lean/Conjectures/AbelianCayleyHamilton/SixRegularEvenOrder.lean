import Mathlib
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Westlund

/- The involution and residual cases adapt AlspachSixReg v1.2.0 by
Qian Peng and Peiwei Wu, DOI 10.5281/zenodo.25157893. The MIT license
is reproduced in SpecGate. All five hypotheses are discharged here.
The quartic, odd and wide cases use verified community results.
Dean and Westlund establish the two remaining cases by constructions
with alternating switches and oriented cuts. -/

theorem Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder : (by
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
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3) := by
  intro _ _ A _ _ _ S _ h
  exact SixBridge.finish S h SixBridge.foundations
