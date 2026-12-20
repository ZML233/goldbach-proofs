import Mathlib

theorem Conjectures.Goldbach.Hpz34mProject : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (B S : Finset ℕ),
      ((∃ x ∈ B, ∀ E ∈ F, (E ∩ insert x S).Nonempty) ↔
        (∀ h : ℕ → Finset ℕ, (∀ x ∈ B, h x ∈ F ∧ x ∉ h x) →
          (S ∩ B.biUnion h).Nonempty))) := by
  intro F B S
  constructor
  · rintro ⟨x0, hx0B, hx0⟩ h hh
    obtain ⟨y, hy⟩ := hx0 (h x0) (hh x0 hx0B).1
    rw [Finset.mem_inter, Finset.mem_insert] at hy
    obtain ⟨hyh, hyx⟩ := hy
    have hyS : y ∈ S := by
      rcases hyx with hEq | hyS
      · exact absurd (hEq ▸ hyh) (hh x0 hx0B).2
      · exact hyS
    refine ⟨y, ?_⟩
    rw [Finset.mem_inter]
    refine ⟨hyS, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨x0, hx0B, hyh⟩
  · intro h
    by_contra hcon
    have hcon' : ∀ x ∈ B, ∃ E ∈ F, ¬ (E ∩ insert x S).Nonempty := by
      intro x hxB
      by_contra hx'
      apply hcon
      refine ⟨x, hxB, fun E hE => ?_⟩
      by_contra hne
      exact hx' ⟨E, hE, hne⟩
    let hf : ℕ → Finset ℕ := fun x => if hx : x ∈ B then (hcon' x hx).choose else ∅
    have hh : ∀ x ∈ B, hf x ∈ F ∧ x ∉ hf x := by
      intro x hxB
      have hspec := (hcon' x hxB).choose_spec
      have hfx : hf x = (hcon' x hxB).choose := by
        simp only [hf, hxB, ↓reduceDIte]
      rw [hfx]
      constructor
      · exact hspec.1
      · intro hmem
        apply hspec.2
        exact ⟨x, by
          rw [Finset.mem_inter]
          exact ⟨hmem, Finset.mem_insert_self x S⟩⟩
    obtain ⟨y, hy⟩ := h hf hh
    rw [Finset.mem_inter] at hy
    obtain ⟨hyS, hyB⟩ := hy
    rw [Finset.mem_biUnion] at hyB
    obtain ⟨x0, hx0B, hyh⟩ := hyB
    have hspec := (hcon' x0 hx0B).choose_spec
    have hfx0 : hf x0 = (hcon' x0 hx0B).choose := by
      simp only [hf, hx0B, ↓reduceDIte]
    rw [hfx0] at hyh
    apply hspec.2
    exact ⟨y, by
      rw [Finset.mem_inter]
      exact ⟨hyh, Finset.mem_insert_of_mem hyS⟩⟩
