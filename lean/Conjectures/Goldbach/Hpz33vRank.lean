import Mathlib

theorem Conjectures.Goldbach.Hpz33vRank : (by
  classical
  exact
    ∀ (Q I : Finset ℕ) (P : ℕ → Finset ℕ) (b : ℕ), (∀ i ∈ I, P i ⊆ Q) →
      let ok := fun R : Finset ℕ =>
        R ⊆ I ∧ ∀ D ⊆ Q, D.card ≤ b → ∀ i ∈ I, Disjoint (P i) D →
          ∃ j ∈ R, j ≤ i ∧ Disjoint (P j) D
      let R := I.filter (fun i : ℕ => ∃ D ⊆ Q, D.card ≤ b ∧ Disjoint (P i) D ∧
        ∀ j ∈ I, j < i → (P j ∩ D).Nonempty)
      ok R ∧ ∀ S : Finset ℕ, ok S → R ⊆ S) := by
  classical
  intro Q I P b _ ok R
  constructor
  · refine ⟨Finset.filter_subset _ _,?_⟩
    intro D hd hc i hi hdi
    let X := I.filter (fun j => Disjoint (P j) D)
    have hx : i ∈ X := Finset.mem_filter.mpr ⟨hi,hdi⟩
    have hn : X.Nonempty := ⟨i,hx⟩
    let j := X.min' hn
    obtain ⟨hj,hdj⟩ := Finset.mem_filter.mp (show j ∈ X from Finset.min'_mem X hn)
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,D,hd,hc,hdj,?_⟩,Finset.min'_le X i hx,hdj⟩
    intro l hl hlt
    by_contra h
    have hdis : Disjoint (P l) D := by
      exact Finset.disjoint_left.mpr fun x a b => h ⟨x,Finset.mem_inter.mpr ⟨a,b⟩⟩
    have hle : j ≤ l := Finset.min'_le X l (Finset.mem_filter.mpr ⟨hl,hdis⟩)
    exact (not_lt_of_ge hle) hlt
  · intro S hs i hi
    obtain ⟨hi,D,hd,hc,hdi,hm⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,hj,hle,hdj⟩ := hs.2 D hd hc i hi hdi
    rcases lt_or_eq_of_le hle with h|h
    · obtain ⟨x,hx⟩ := hm j (hs.1 hj) h
      exact (Finset.disjoint_left.mp hdj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).elim
    · exact h ▸ hj
