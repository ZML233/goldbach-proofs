import Mathlib
import Conjectures.AbelianCayleyHamilton.LexicographicAndEquipartite.LexProd

theorem Conjectures.AbelianCayleyHamilton.LexicographicAndEquipartite : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let lexProd : ∀ {V₁ V₂ : Type}, SimpleGraph V₁ → SimpleGraph V₂ → SimpleGraph (V₁ × V₂) :=
    fun G₁ G₂ =>
      { Adj := fun p q => G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)
        symm := ⟨fun _ _ h =>
          h.elim (fun h1 => Or.inl (G₁.adj_symm h1)) (fun ⟨he, h2⟩ => Or.inr ⟨he.symm, G₂.adj_symm h2⟩)⟩
        loopless := ⟨fun _ h =>
          h.elim G₁.irrefl (fun ⟨_, h2⟩ => G₂.irrefl h2)⟩ }
  exact
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
      1 ≤ r → 1 ≤ Fintype.card V₂ →
      HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
      HasHamiltonDecomp (lexProd G₁ G₂) (r * Fintype.card V₂ + s)) ∧
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (k : ℕ),
      2 ≤ Fintype.card V₁ → 1 ≤ Fintype.card V₂ →
      (Fintype.card V₁ - 1) * Fintype.card V₂ = 2 * k →
      HasHamiltonDecomp (lexProd (⊤ : SimpleGraph V₁) (⊥ : SimpleGraph V₂)) k)) :=
  ⟨LexEquipartiteProof.part1_lexProd, LexEquipartiteProof.part2_equipartite⟩
