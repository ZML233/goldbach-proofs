import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz71vShell : (by
  classical
  exact
    ∀ (n : ℕ) (f : Fin n → ℕ) (a : ℕ),
      (∀ i, Nat.Prime (f i) ∧ a ≤ f i) → (∃ i, f i = a) →
      let q := ∏ i, f i
      let S := Finset.univ.image f
      let H := ∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card
      let C := fun k : ℕ => ((S.erase a).powersetCard k).filter (fun T =>
        (∏ x ∈ T, x)^2 ≤ q ∧ q < (a * ∏ x ∈ T, x)^2)
      2 ≤ n → q < a^8 →
      H = ((C 2).card : ℤ) - (C 1).card - (C 3).card) := by
  classical
  intro n f a hf ha q S H C hn hq
  obtain ⟨i, hi⟩ := ha
  have am : a ∈ S := mem_image.mpr ⟨i, mem_univ _, hi⟩
  have ap : 1 ≤ a := hi ▸ (hf i).1.pos
  have aq : a^2 ≤ q := by
    calc
      _ ≤ a^n := Nat.pow_le_pow_right ap hn
      _ = ∏ _i : Fin n, a := by simp
      _ ≤ q := prod_le_prod fun j _ => (hf j).2
  let W := fun T : Finset ℕ => (∏ x ∈ T, x)^2 ≤ q ∧ q < (a * ∏ x ∈ T, x)^2
  have count (k : ℕ) : ((C k).card : ℤ) =
      ∑ T ∈ (S.erase a).powerset, if T.card = k ∧ W T then (1 : ℤ) else 0 := by
    unfold C
    rw [powersetCard_eq_filter, filter_filter, ← sum_filter]
    simp [W]
  unfold H
  rw [show S.powerset = (insert a (S.erase a)).powerset by rw [insert_erase am],
    sum_filter, sum_powerset_insert (notMem_erase a S), ← sum_add_distrib,
    count, count, count, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro T ht
  have sub := mem_powerset.mp ht
  have atn : a ∉ T := fun h => notMem_erase a S (sub h)
  rw [prod_insert atn, card_insert_of_notMem atn]
  conv_lhs => rw [pow_succ (-1 : ℤ) T.card]
  have bound : (∏ x ∈ T, x)^2 ≤ (a * ∏ x ∈ T, x)^2 :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ap) _
  by_cases hw : W T
  · have small : T.card < 4 := by
      by_contra! hc
      have hh : a^4 ≤ ∏ x ∈ T, x := by
        calc
          _ ≤ a^T.card := Nat.pow_le_pow_right ap hc
          _ = ∏ _x ∈ T, a := by simp
          _ ≤ _ := by
            apply prod_le_prod
            intro x hx
            obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_erase.mp (sub hx)).2
            exact (hf j).2
      apply hq.not_ge
      rw [show a^8 = (a^4)^2 by ring]
      exact (Nat.pow_le_pow_left hh 2).trans hw.1
    have ne : T.card ≠ 0 := by
      intro hz
      have h := hw.2
      rw [card_eq_zero.mp hz, prod_empty, mul_one] at h
      exact h.not_ge aq
    rw [ite_eq_left hw.1, ite_eq_right hw.2.not_ge]
    have casesT : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases casesT with h|h|h <;> norm_num [h, hw]
  · simp only [hw, and_false, ↓reduceIte]
    unfold W at hw
    split_ifs <;> omega


