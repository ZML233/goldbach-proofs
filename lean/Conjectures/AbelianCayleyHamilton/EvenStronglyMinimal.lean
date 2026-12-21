import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Combination

/- We induct on the number of inverse pairs. In the even case, first
   pass to the quotient by an even-order generator. Lift the quotient
   tours as horizontal circuits and merge them by exchanging squares
   with the vertical fibres. Combination handles the choice of a main
   tour. ThreeNetwork and FourNetwork treat the two parity cases.
   The odd-order case and the degree-four base case use the verified
   community results OddOrderMinimalGen and FourRegularComplete. -/

theorem Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal : (by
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
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    Even (Fintype.card A) → IsValidCayleyGen S k →
    (∀ s ∈ S, s + s ∉ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) := by
  intro _ _ A _ _ _ S k _ h strong
  obtain ⟨hk,nz,symm,card,top⟩ := h
  have g : EvenLift.Good S k := ⟨nz,symm,card,top,strong⟩
  exact (HamDecomp.perm_iff _ _ (g.card_three hk)).mpr
    (EvenLift.solve EvenLift.combination k A S hk g)
