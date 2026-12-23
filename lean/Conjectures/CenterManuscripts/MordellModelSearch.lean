import Mathlib.Computability.Partrec

theorem Conjectures.CenterManuscripts.MordellModelSearch : (by
  classical
  exact ∀ (D : Set ℕ) (test : ℕ → ℕ → Bool), Computable₂ test → (∀ x ∈ D, ∃ n, test x n = true) → ∃ pick : ℕ →. ℕ, Partrec pick ∧ ∀ x ∈ D, ∃ n ∈ pick x, test x n = true ∧ ∀ m < n, test x m = false) := by
  classical
  intro D test h hex
  refine ⟨fun x => Nat.rfind (test x),Partrec.rfind h.partrec₂,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := hex x hx
  obtain ⟨n,hn,_⟩ := Nat.rfind_min' hm
  refine ⟨n,hn,?_,?_⟩
  · exact (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  · intro k hk
    exact (Part.mem_some_iff.mp (Nat.rfind_min hn hk)).symm
