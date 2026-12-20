import Mathlib

theorem Conjectures.Goldbach.Hpz33sTight : (by
  classical
  exact
    ∀ (J P : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (b : ℕ → ℕ),
      let ok := fun c : ℕ → ℕ => ∀ p ∈ P, ∃ i ∈ A p, ∀ j ∈ J, e i j ≤ c j
      ok b →
      ((∀ c : ℕ → ℕ, ok c → (∀ j ∈ J, c j ≤ b j) → ∀ j ∈ J, c j = b j) ↔
        (∀ j ∈ J, 0 < b j → ∃ p ∈ P, ∀ i ∈ A p, (∀ h ∈ J, e i h ≤ b h) → e i j = b j))) := by
  classical
  intro J P A e b ok hb
  constructor
  · intro hm j hj hp
    by_contra! hn
    let c := fun h => if h = j then b j - 1 else b h
    have hc : ok c := by
      intro p h
      obtain ⟨i,hi,he,hne⟩ := hn p h
      refine ⟨i,hi,?_⟩
      intro t ht
      by_cases hh : t = j
      · subst t
        have := he j hj
        simp only [c,ite_true]
        omega
      · simpa [c,hh] using he t ht
    have hl : ∀ h ∈ J, c h ≤ b h := by
      intro h _
      by_cases hh : h = j
      · subst h
        simp [c]
      · simp [c,hh]
    have := hm c hc hl j hj
    simp only [c,ite_true] at this
    omega
  · intro ht c hc hl j hj
    have hu := hl j hj
    by_cases h : 0 < b j
    · obtain ⟨p,hp,hq⟩ := ht j hj h
      obtain ⟨i,hi,he⟩ := hc p hp
      have heq := hq i hi fun u h => (he u h).trans (hl u h)
      have := he j hj
      omega
    · omega
