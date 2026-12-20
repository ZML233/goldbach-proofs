import Mathlib

private lemma card_range_filter_lt' (n b s : ℕ) :
    ((Finset.range n).filter (fun i => b + i < s)).card = min n (s - b) := by
  rw [Finset.range_eq_Ico]
  rw [show ((Finset.Ico 0 n).filter (fun i => b + i < s)) =
      Finset.Ico 0 (min n (s - b)) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega]
  simp

private lemma card_range_filter_bounds' (n L U : ℕ) :
    ((Finset.range n).filter (fun i => L ≤ i ∧ i < U)).card = min n U - L := by
  rw [Finset.range_eq_Ico]
  have h : ((Finset.Ico 0 n).filter (fun i => L ≤ i ∧ i < U)) =
      ((Finset.Ico 0 n).filter (fun i => L ≤ i)).filter (fun i => i < U) := by
    ext i
    simp only [Finset.mem_filter]
    tauto
  rw [h, Finset.Ico_filter_le, Finset.Ico_filter_lt]
  simp only [Nat.max_eq_right (Nat.zero_le L)]
  simp

theorem Conjectures.Goldbach.Hpz50aArc : (by
  classical
  exact
    ∀ d r s a : ℕ, r < d → s < d →
      let h := ((Finset.range r).filter (fun i => (a+i) % d < s)).card
      h ≤ min r s ∧ (h = min r s ↔
        (r = 0 ∨ s = 0 ∨ (r ≤ s ∧ a % d ≤ s-r) ∨ (s ≤ r ∧ (d-a % d) % d ≤ r-s)))) := by
  classical
  intro d r s a hr hs
  dsimp only
  set b := a % d with hbdef
  have hd : 0 < d := by omega
  have hb : b < d := Nat.mod_lt a hd
  have hmod : ∀ i, i < d → (a + i) % d = (b + i) % d := by
    intro i hi
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have hp : ∀ i, i < r →
      ((b + i) % d < s ↔
        b + i < s ∨ (d ≤ b + i ∧ b + i < d + s)) := by
    intro i hi
    have hid : i < d := by omega
    have hbi : b + i < 2 * d := by omega
    by_cases hlt : b + i < d
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hge : d ≤ b + i := by omega
      have hy : b + i - d < d := by omega
      have hx : b + i = (b + i - d) + d := by omega
      have hm : (b + i) % d = b + i - d := by
        calc
          (b + i) % d = ((b + i - d) + d) % d := congrArg (fun x => x % d) hx
          _ = (b + i - d) % d := Nat.add_mod_right _ _
          _ = b + i - d := Nat.mod_eq_of_lt hy
      rw [hm]
      omega
  have hsplit :
      (Finset.range r).filter (fun i => (a + i) % d < s) =
      ((Finset.range r).filter (fun i => b + i < s)) ∪
      ((Finset.range r).filter (fun i => d ≤ b + i ∧ b + i < d + s)) := by
    ext i
    by_cases hir : i < r
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, hir, true_and]
      rw [hmod i (by omega)]
      exact hp i hir
    · simp [hir]
  have hdisj : Disjoint
      ((Finset.range r).filter (fun i => b + i < s))
      ((Finset.range r).filter (fun i => d ≤ b + i ∧ b + i < d + s)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    omega
  have hB :
      ((Finset.range r).filter (fun i => d ≤ b + i ∧ b + i < d + s)) =
      ((Finset.range r).filter (fun i => d - b ≤ i ∧ i < d + s - b)) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, h1, h2⟩
      exact ⟨hi, by omega, by omega⟩
    · rintro ⟨hi, h1, h2⟩
      exact ⟨hi, by omega, by omega⟩
  have hformula :
      ((Finset.range r).filter (fun i => (a + i) % d < s)).card =
        min r (s - b) + (min r (d + s - b) - (d - b)) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    rw [card_range_filter_lt']
    rw [hB, card_range_filter_bounds']
  rw [hformula]
  have hmodb : (d - b) % d = if b = 0 then 0 else d - b := by
    split_ifs with hb0
    · rw [hb0, Nat.sub_zero, Nat.mod_self]
    · apply Nat.mod_eq_of_lt
      omega
  rw [hmodb]
  by_cases hb0 : b = 0
  · rw [if_pos hb0]
    omega
  · rw [if_neg hb0]
    omega
