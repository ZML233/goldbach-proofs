import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz34sWitness : (by
  classical
  exact
    ∀ (M X : Finset ℕ) (A : ℕ → Finset ℕ),
      let ok := fun Y : Finset ℕ => ∀ t ∈ M, (Y ∩ A t).Nonempty
      ok X →
      ((∀ Y ⊆ X, ok Y → Y = X) ↔
        (∃ f : ℕ → ℕ, Set.InjOn f (↑X : Set ℕ) ∧ ∀ x ∈ X, f x ∈ M ∧ X ∩ A (f x) = {x}))) := by
  classical
  intro M X A
  dsimp only
  intro hok
  constructor
  · intro hmin
    have hpriv : ∀ x ∈ X, ∃ t ∈ M, X ∩ A t = {x} := by
      intro x hx
      by_contra hno
      have hne : ∀ t ∈ M, X ∩ A t ≠ {x} := by
        intro t ht heq
        exact hno ⟨t, ht, heq⟩
      have hokY : ∀ t ∈ M, ((X.erase x) ∩ A t).Nonempty := by
        intro t ht
        obtain ⟨y, hy⟩ := hok t ht
        rcases Finset.mem_inter.1 hy with ⟨hyX, hyA⟩
        by_cases hyx : y = x
        · have hxAt : x ∈ A t := by rwa [hyx] at hyA
          have hex : ∃ z ∈ X ∩ A t, z ≠ x := by
            by_contra hnone
            push_neg at hnone
            exact hne t ht (by
              ext z
              constructor
              · intro hz
                exact Finset.mem_singleton.2 (hnone z hz)
              · intro hz
                rw [Finset.mem_singleton.1 hz]
                exact Finset.mem_inter.2 ⟨hx, hxAt⟩)
          obtain ⟨z, hz, hzx⟩ := hex
          exact ⟨z, Finset.mem_inter.2 ⟨
            Finset.mem_erase.2 ⟨hzx, (Finset.mem_inter.1 hz).1⟩,
            (Finset.mem_inter.1 hz).2⟩⟩
        · exact ⟨y, Finset.mem_inter.2 ⟨
            Finset.mem_erase.2 ⟨hyx, hyX⟩, hyA⟩⟩
      have hminY := hmin (X.erase x) (Finset.erase_subset _ _) hokY
      have hmem : x ∈ X.erase x := by rw [hminY]; exact hx
      exact (Finset.notMem_erase x X) hmem
    let f : ℕ → ℕ := fun x => if hx : x ∈ X then Classical.choose (hpriv x hx) else 0
    have hf_mem : ∀ x ∈ X, f x ∈ M := by
      intro x hx
      dsimp only [f]
      rw [dif_pos hx]
      exact (Classical.choose_spec (hpriv x hx)).1
    have hf_int : ∀ x ∈ X, X ∩ A (f x) = {x} := by
      intro x hx
      dsimp only [f]
      rw [dif_pos hx]
      exact (Classical.choose_spec (hpriv x hx)).2
    refine ⟨f, ?_, ?_⟩
    · intro x hx y hy hxy
      have h1 := hf_int x hx
      have h2 := hf_int y hy
      rw [hxy, h2] at h1
      have hyx : y = x := by
        have : y ∈ ({x} : Finset ℕ) := by rw [← h1]; simp
        exact Finset.mem_singleton.1 this
      exact hyx.symm
    · intro x hx
      exact ⟨hf_mem x hx, hf_int x hx⟩
  · rintro ⟨f, hinj, hprop⟩ Y hYX hokY
    apply Finset.Subset.antisymm hYX
    intro x hx
    obtain ⟨y, hy⟩ := hokY (f x) (hprop x hx).1
    rcases Finset.mem_inter.1 hy with ⟨hyY, hyA⟩
    have hyX : y ∈ X := hYX hyY
    have hyx : y = x := by
      have hyint : y ∈ X ∩ A (f x) := Finset.mem_inter.2 ⟨hyX, hyA⟩
      rw [(hprop x hx).2] at hyint
      exact Finset.mem_singleton.1 hyint
    rw [← hyx]
    exact hyY
