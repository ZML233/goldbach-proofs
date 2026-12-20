import Mathlib

theorem Conjectures.Goldbach.Hpz38aBlind : (by
  classical
  exact
    let Q : Finset (ℕ × ℕ × ℕ) := {(0,0,0),(0,1,1),(1,0,1),(1,1,0),(2,2,2),(0,2,2),(1,2,2)}
    let U := Finset.range 3
    let ok := fun S : Finset (ℕ × ℕ × ℕ) =>
      U ⊆ S.image Prod.fst ∧ U ⊆ S.image (fun x => x.2.1) ∧ U ⊆ S.image (fun x => x.2.2)
    (∃ S ⊆ Q, S.card = 4 ∧ ok S) ∧ (∀ S ⊆ Q, ok S → 4 ≤ S.card) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ a b c : ℕ → ZMod m,
      (∀ x ∈ Q, a x.1 + b x.2.1 + c x.2.2 = 0) →
      (∑ i ∈ U, (a i + b i + c i)) = 0)) := by
  classical
  intro Q U ok
  refine ⟨?_,?_,?_⟩
  · refine ⟨{(0,0,0),(0,1,1),(1,0,1),(2,2,2)},?_,?_,?_⟩ <;>
      (try dsimp only [ok,Q,U]) <;> decide +kernel
  · have hv : ∀ S ∈ Q.powerset, ok S → 4 ≤ S.card := by
      dsimp only [ok,Q,U]
      decide +kernel
    exact fun S h => hv S (Finset.mem_powerset.mpr h)
  · intro m _ a b c h
    have h0 : a 0 + b 0 + c 0 = 0 := h (0,0,0) (by simp [Q])
    have h1 : a 0 + b 1 + c 1 = 0 := h (0,1,1) (by simp [Q])
    have h2 : a 2 + b 2 + c 2 = 0 := h (2,2,2) (by simp [Q])
    have h3 : a 0 + b 2 + c 2 = 0 := h (0,2,2) (by simp [Q])
    have h4 : a 1 + b 2 + c 2 = 0 := h (1,2,2) (by simp [Q])
    have ea : a 1 = a 0 := add_right_cancel (add_right_cancel (h4.trans h3.symm))
    simp [U, Finset.sum_range_succ, ea, h0, h1, h2]
