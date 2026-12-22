import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

theorem Conjectures.Bsd.ClosureTensorLexMax : (by classical exact ∀ {A : Set (ℕ → ℝ)}, IsCompact A → A.Nonempty → ∃ x ∈ A, ∀ (n : ℕ), ∀ y ∈ A, (∀ k < n, y k = x k) → y n ≤ x n) := by

  intro A ha hn
  let S : ℕ → Set (ℕ → ℝ) := Nat.rec A fun n s => {x ∈ s | ∀ y ∈ s, y n ≤ x n}
  have ds (n : ℕ) : S (n+1) ⊆ S n := fun _ h => h.1
  have cc (n : ℕ) : IsCompact (S n) ∧ (S n).Nonempty := by
    induction n with
    | zero => exact ⟨ha,hn⟩
    | succ n ih =>
      obtain ⟨x,hx,hm⟩ := ih.1.exists_isMaxOn ih.2 (continuous_apply n).continuousOn
      refine ⟨?_,x,hx,fun y hy => hm hy⟩
      have e : S (n+1) = S n ∩ {y | x n ≤ y n} := by
        ext z
        constructor
        · intro h
          exact ⟨h.1,h.2 x hx⟩
        · intro h
          exact ⟨h.1,fun y hy => le_trans (hm hy) h.2⟩
      rw [e]
      exact ih.1.inter_right (isClosed_le continuous_const (continuous_apply n))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S ds
    (fun n => (cc n).2) ha (fun n => (cc n).1.isClosed)
  have h := Set.mem_iInter.mp hx
  refine ⟨x,h 0,?_⟩
  intro n y hy he
  apply (h (n+1)).2 y
  induction n with
  | zero => exact hy
  | succ n ih =>
    exact ⟨ih (fun k hk => he k (by omega)),fun z hz =>
      ((h (n+1)).2 z hz).trans_eq (he n (by omega)).symm⟩
