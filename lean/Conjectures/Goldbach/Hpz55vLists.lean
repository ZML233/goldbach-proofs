import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz55vLists : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (m w : ℕ → ℕ) (A : ℕ → Finset ℕ),
      (∀ i ∈ I, 0 < m i) →
      (∑ i ∈ I, w i * ∑ a ∈ A i, ((X.filter (fun x => x % m i = a)).card.choose 2)) =
        ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
          ∑ i ∈ I.filter (fun i => x % m i = y % m i ∧ x % m i ∈ A i), w i) := by
  classical
  intro X I m w A _hm
  have key : ∀ S : Finset ℕ, ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = S.card.choose 2 := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S hlt ih =>
      have ha : a ∉ S := fun h => lt_irrefl a (hlt a h)
      have hset : ((insert a S ×ˢ insert a S).filter (fun p => p.1 < p.2))
          = ((S ×ˢ S).filter (fun p => p.1 < p.2)) ∪ (S ×ˢ {a}) := by
        ext p
        simp only [mem_filter, mem_product, mem_insert, mem_union, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · rw [h1, h2] at h3
              exact absurd h3 (lt_irrefl _)
            · rw [h1] at h3
              exact absurd h3 (not_lt.mpr (hlt p.2 h2).le)
          · rcases h2 with h2 | h2
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨Or.inr h1, Or.inr h2⟩, h3⟩
          · exact ⟨⟨Or.inr h1, Or.inl h2⟩, by rw [h2]; exact hlt p.1 h1⟩
      have hdisj : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2)) (S ×ˢ {a}) := by
        rw [disjoint_left]
        intro p hp hq
        rw [mem_filter, mem_product] at hp
        rw [mem_product, mem_singleton] at hq
        exact ha (hq.2 ▸ hp.1.2)
      rw [hset, card_union_of_disjoint hdisj, ih, card_product, card_singleton, mul_one,
        card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [show Nat.succ 1 = 2 from rfl]
      omega
  set cnt : ℕ → ℕ := fun i =>
    ((X ×ˢ X).filter
      (fun p => p.1 < p.2 ∧ p.1 % m i = p.2 % m i ∧ p.1 % m i ∈ A i)).card with hcnt
  have hL : ∀ i : ℕ, (∑ a ∈ A i, ((X.filter (fun x => x % m i = a)).card.choose 2)) = cnt i := by
    intro i
    have hstep : ∀ a : ℕ,
        ((X.filter (fun x => x % m i = a)) ×ˢ (X.filter (fun x => x % m i = a))).filter
            (fun p => p.1 < p.2)
          = (X ×ˢ X).filter (fun p => p.1 < p.2 ∧ p.1 % m i = a ∧ p.2 % m i = a) := by
      intro a
      ext p
      simp only [mem_filter, mem_product]
      tauto
    calc (∑ a ∈ A i, ((X.filter (fun x => x % m i = a)).card.choose 2))
        = ∑ a ∈ A i,
            ((X ×ˢ X).filter (fun p => p.1 < p.2 ∧ p.1 % m i = a ∧ p.2 % m i = a)).card := by
          refine sum_congr rfl fun a _ => ?_
          rw [← key, hstep a]
      _ = ∑ a ∈ A i, ∑ p ∈ X ×ˢ X,
            (if p.1 < p.2 ∧ p.1 % m i = a ∧ p.2 % m i = a then 1 else 0) :=
          sum_congr rfl fun a _ => card_filter _ _
      _ = ∑ p ∈ X ×ˢ X, ∑ a ∈ A i,
            (if p.1 < p.2 ∧ p.1 % m i = a ∧ p.2 % m i = a then 1 else 0) := sum_comm
      _ = cnt i := by
          simp only [hcnt]
          rw [card_filter]
          refine sum_congr rfl fun p _ => ?_
          by_cases h1 : p.1 < p.2
          · by_cases h2 : p.1 % m i = p.2 % m i
            · have hinner : ∀ a ∈ A i,
                  (if p.1 < p.2 ∧ p.1 % m i = a ∧ p.2 % m i = a then 1 else 0)
                    = (if p.1 % m i = a then (1:ℕ) else 0) := by
                intro a _
                by_cases h3 : p.1 % m i = a
                · rw [if_pos ⟨h1, h3, by rw [← h2]; exact h3⟩, if_pos h3]
                · rw [if_neg (by tauto), if_neg h3]
              rw [sum_congr rfl hinner, Finset.sum_ite_eq]
              by_cases h4 : p.1 % m i ∈ A i
              · rw [if_pos h4, if_pos ⟨h1, h2, h4⟩]
              · rw [if_neg h4, if_neg (by tauto)]
            · rw [if_neg (by tauto)]
              refine sum_eq_zero fun a _ => ?_
              rw [if_neg (by rintro ⟨-, e1, e2⟩; exact h2 (by rw [e1, e2]))]
          · rw [if_neg (by tauto)]
            exact sum_eq_zero fun a _ => if_neg (by tauto)
  have hR : (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
        ∑ i ∈ I.filter (fun i => x % m i = y % m i ∧ x % m i ∈ A i), w i)
      = ∑ i ∈ I, w i * cnt i := by
    have h1 : ∀ x : ℕ, (∑ y ∈ X.filter (fun y => x < y),
          ∑ i ∈ I.filter (fun i => x % m i = y % m i ∧ x % m i ∈ A i), w i)
        = ∑ y ∈ X, ∑ i ∈ I,
            (if x < y ∧ x % m i = y % m i ∧ x % m i ∈ A i then w i else 0) := by
      intro x
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hxy : x < y
      · rw [if_pos hxy, sum_filter]
        exact sum_congr rfl fun i _ => by
          by_cases hcond : x % m i = y % m i ∧ x % m i ∈ A i
          · rw [if_pos hcond, if_pos ⟨hxy, hcond⟩]
          · rw [if_neg hcond, if_neg (by tauto)]
      · rw [if_neg hxy]
        exact (sum_eq_zero fun i _ => if_neg (by tauto)).symm
    calc (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
            ∑ i ∈ I.filter (fun i => x % m i = y % m i ∧ x % m i ∈ A i), w i)
        = ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ I,
            (if x < y ∧ x % m i = y % m i ∧ x % m i ∈ A i then w i else 0) :=
          sum_congr rfl fun x _ => h1 x
      _ = ∑ x ∈ X, ∑ i ∈ I, ∑ y ∈ X,
            (if x < y ∧ x % m i = y % m i ∧ x % m i ∈ A i then w i else 0) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ i ∈ I, ∑ x ∈ X, ∑ y ∈ X,
            (if x < y ∧ x % m i = y % m i ∧ x % m i ∈ A i then w i else 0) := sum_comm
      _ = ∑ i ∈ I, w i * cnt i := by
          refine sum_congr rfl fun i _ => ?_
          simp only [hcnt]
          rw [card_filter, mul_sum, ← Finset.sum_product']
          refine sum_congr rfl fun p _ => ?_
          by_cases hcond : p.1 < p.2 ∧ p.1 % m i = p.2 % m i ∧ p.1 % m i ∈ A i
          · rw [if_pos hcond, if_pos hcond, mul_one]
          · rw [if_neg hcond, if_neg hcond, mul_zero]
  rw [hR]
  exact sum_congr rfl fun i _ => by rw [hL i]
