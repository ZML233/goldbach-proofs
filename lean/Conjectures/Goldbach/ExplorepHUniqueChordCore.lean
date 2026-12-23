import Mathlib

theorem Conjectures.Goldbach.ExplorepHUniqueChordCore : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let R := (Finset.range N).filter (fun x => 3 < x ∧ x+3 < N ∧ x.Prime ∧ (N-x).Prime)
    let C := R.filter (fun x => 2*x < N ∧
      (R.filter (fun y => y+(N-2*x) ∈ R)).card = 1)
    ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a+c = 2*b → a = c) := by
  classical
  intro N _ _ R C a ha b hb c hc he
  have refl (x : ℕ) (hx : x ∈ R) : N-x ∈ R := by
    obtain ⟨hr, h1,h2,hp,hq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
      hq, by rwa [show N-(N-x)=x by omega]⟩
  have ha' := (Finset.mem_filter.mp ha).1
  have hc' := (Finset.mem_filter.mp hc).1
  obtain ⟨hb',hbn,hcard⟩ := Finset.mem_filter.mp hb
  let F := R.filter (fun y => y+(N-2*b) ∈ R)
  have h1 : a ∈ F := Finset.mem_filter.mpr ⟨ha', by
    rw [show a+(N-2*b)=N-c by omega]
    exact refl c hc'⟩
  have h2 : c ∈ F := Finset.mem_filter.mpr ⟨hc', by
    rw [show c+(N-2*b)=N-a by omega]
    exact refl a ha'⟩
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show F.card = 1 from hcard)
  rw [hz, Finset.mem_singleton] at h1 h2
  exact h1.trans h2.symm
