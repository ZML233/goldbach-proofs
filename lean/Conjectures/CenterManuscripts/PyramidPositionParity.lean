import Mathlib

theorem Conjectures.CenterManuscripts.PyramidPositionParity : (by
  classical
  exact ∀ (N : ℕ) (σ : Equiv.Perm (Fin N)), (∀ i, i.val = 0 → (σ i).val = 0) → (∀ i j, i.val+1=j.val → Nat.Prime ((σ i).val+(σ j).val+2)) → ∀ i, (σ i).val % 2 = i.val % 2) := by
  intro N σ hzero hstep i
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => rw [hzero _ rfl]
  | succ n ih =>
    have hn' : n < N := Nat.lt_of_succ_lt hn
    let i : Fin N := ⟨n, hn'⟩
    let j : Fin N := ⟨n + 1, hn⟩
    have hne : (σ i).val ≠ (σ j).val := by
      intro he
      have h : i = j := σ.injective (Fin.ext he)
      have : n = n + 1 := congrArg Fin.val h
      omega
    have hp := (hstep i j rfl).eq_two_or_odd
    have hi : (σ i).val % 2 = n % 2 := ih hn'
    change (σ j).val % 2 = (n + 1) % 2
    omega
