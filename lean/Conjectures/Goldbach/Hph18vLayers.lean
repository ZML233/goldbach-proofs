import Mathlib

theorem Conjectures.Goldbach.Hph18vLayers : (by
  classical
  exact
    ∀ (n q : ℕ) (v : ℕ → ℕ), 0 < q → (∀ i < n, v i ≤ q) →
    ∃ F : ℕ → Finset ℕ, (∀ a < q, F a ⊆ Finset.range n) ∧
      (∀ i < n, ((Finset.range q).filter (fun a => i ∈ F a)).card = v i) ∧
      ∀ l h : ℕ, l ≤ h → h ≤ n → ∀ a < q, ∀ b < q,
        (F a ∩ Finset.Ico l h).card ≤ (F b ∩ Finset.Ico l h).card + 1) := by
  classical
  intro n q v hq hv
  let S := fun i => ∑ t ∈ Finset.range i, v t
  let A := fun i a => (S i + a) / q
  let F := fun a => (Finset.range n).filter (fun i => A i a < A (i+1) a)
  have cycle (s : ℕ) : ∑ a ∈ Finset.range q, (s + a) / q = s := by
    induction s with
    | zero =>
      apply Finset.sum_eq_zero
      intro i hi
      rw [zero_add]
      exact Nat.div_eq_of_lt (Finset.mem_range.mp hi)
    | succ s ih =>
      have u := Finset.sum_range_succ (fun i => (s+i)/q) q
      have t := Finset.sum_range_succ' (fun i => (s+i)/q) q
      rw [ih, Nat.add_div_right _ hq] at u
      simp only [Nat.add_zero,Nat.succ_eq_add_one] at t u
      rw [show (∑ a ∈ Finset.range q, (s.succ+a)/q) =
          ∑ a ∈ Finset.range q, (s+(a+1))/q from Finset.sum_congr rfl
            (fun a _ => by rw [show s.succ+a = s+(a+1) by omega])]
      have e := u.symm.trans t
      omega
  have mono (i a b : ℕ) (h : a ≤ b) : A i a ≤ A i b :=
    Nat.div_le_div_right (by omega : S i + a ≤ S i + b)
  have narrow (i a b : ℕ) (ha : a < q) : A i a ≤ A i b + 1 := by
    have hh := mono i a (b+q) (by omega)
    unfold A at *
    rw [← Nat.add_assoc, Nat.add_div_right _ hq] at hh
    exact hh
  have inc (i : ℕ) (hi : i < n) (a : ℕ) :
      A i a + (if i ∈ F a then 1 else 0) = A (i+1) a := by
    have hs : S (i+1) = S i + v i := Finset.sum_range_succ _ i
    have hu := hv i hi
    have lower : A i a ≤ A (i+1) a :=
      Nat.div_le_div_right (by omega : S i + a ≤ S (i+1) + a)
    have upper : A (i+1) a ≤ A i a + 1 := by
      unfold A
      rw [← Nat.add_div_right _ hq]
      exact Nat.div_le_div_right (by omega)
    simp only [F,Finset.mem_filter,Finset.mem_range,hi,true_and]
    split <;> omega
  have span (l h : ℕ) (hl : l ≤ h) (hn : h ≤ n) (a : ℕ) :
      A l a + (F a ∩ Finset.Ico l h).card = A h a := by
    rw [Finset.inter_comm,← Finset.filter_mem_eq_inter,Finset.card_filter]
    induction h,hl using Nat.le_induction with
    | base => simp
    | succ h hle ih =>
      rw [Finset.sum_Ico_succ_top hle,← Nat.add_assoc,ih (by omega)]
      exact inc h (by omega) a
  refine ⟨F,fun a _ => Finset.filter_subset _ _,?_,?_⟩
  · intro i hi
    have h := Finset.sum_congr (s₁:=Finset.range q) rfl (fun a _ => inc i hi a)
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at h
    have h0 : ∑ a ∈ Finset.range q, A i a = S i := cycle (S i)
    have h1 : ∑ a ∈ Finset.range q, A (i+1) a = S i + v i :=
      (cycle (S (i+1))).trans (Finset.sum_range_succ _ i)
    exact Nat.add_left_cancel (by rw [h0,h1] at h; exact h : S i +
      ((Finset.range q).filter (fun a => i ∈ F a)).card = S i + v i)
  · intro l h hl hn a ha b hb
    have h1 := span l h hl hn a
    have h2 := span l h hl hn b
    rcases le_total a b with hab|hba
    · have := mono h a b hab
      have := narrow l b a hb
      omega
    · have := mono l b a hba
      have := narrow h a b ha
      omega
