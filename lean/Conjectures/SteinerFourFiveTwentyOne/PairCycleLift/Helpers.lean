import Mathlib.Data.Finset.Card

namespace Conjectures.SteinerFourFiveTwentyOne.PairCycleLiftAux

lemma val_step_cases {n : ℕ} (k : Fin (2 * n + 3)) :
    (k.val + 1 < 2 * n + 3 ∧ (k + 1).val = k.val + 1) ∨
    (k.val + 1 = 2 * n + 3 ∧ (k + 1).val = 0) := by
  have hk : k.val < 2 * n + 3 := k.isLt
  have h1 : (1 : Fin (2 * n + 3)).val = 1 := by
    change 1 % (2 * n + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases hlt : k.val + 1 < 2 * n + 3
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · have heq : k.val + 1 = 2 * n + 3 := by omega
    exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩

lemma step_cancel {n : ℕ} {i j : Fin (2 * n + 3)} (h : i + 1 = j + 1) : i = j := by
  have hv : (i + 1).val = (j + 1).val := congrArg Fin.val h
  rcases val_step_cases i with ⟨_, hvi⟩ | ⟨_, hvi⟩ <;>
    rcases val_step_cases j with ⟨_, hvj⟩ | ⟨_, hvj⟩ <;>
    exact Fin.ext (by omega)

lemma no_two_cycle {n : ℕ} (i j : Fin (2 * n + 3))
    (h1 : i = j + 1) (h2 : i + 1 = j) : False := by
  have hv1 : i.val = (j + 1).val := congrArg Fin.val h1
  have hv2 : (i + 1).val = j.val := congrArg Fin.val h2
  rcases val_step_cases i with ⟨_, hvi⟩ | ⟨_, hvi⟩ <;>
    rcases val_step_cases j with ⟨_, hvj⟩ | ⟨_, hvj⟩ <;>
    omega

lemma pair_cycle_lift_aux {α : Type*} [DecidableEq α]
    (L : Finset (Finset α))
    (e : Finset α) (he : e.card = 2) (n : ℕ)
    (v : Fin (2 * n + 3) → α) (hv_inj : Function.Injective v)
    (hv_not : ∀ i, v i ∉ e)
    (hv_mem : ∀ i, e ∪ {v i, v (i + 1)} ∈ L) :
    ∃ q : Fin (2 * n + 3) → Finset α, Function.Injective q ∧
      (∀ i, q i ∈ L ∧ e ⊆ q i) ∧ (∀ i, (q i ∩ q (i + 1)).card = 3) := by
  let q : Fin (2 * n + 3) → Finset α := fun i => e ∪ {v i, v (i + 1)}
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j hq
    have hvi : v i ∈ q j := by
      rw [← hq]
      exact Finset.mem_union_right e (Finset.mem_insert_self (v i) {v (i + 1)})
    have hvi1 : v (i + 1) ∈ q j := by
      rw [← hq]
      exact Finset.mem_union_right e
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (v (i + 1))))
    have h1 : i = j ∨ i = j + 1 := by
      rcases Finset.mem_union.mp hvi with h_in_e | h_pair
      · exact False.elim (hv_not i h_in_e)
      · rcases Finset.mem_insert.mp h_pair with h_eq | h_sing
        · exact Or.inl (hv_inj h_eq)
        · exact Or.inr (hv_inj (Finset.mem_singleton.mp h_sing))
    have h2 : i + 1 = j ∨ i + 1 = j + 1 := by
      rcases Finset.mem_union.mp hvi1 with h_in_e | h_pair
      · exact False.elim (hv_not (i + 1) h_in_e)
      · rcases Finset.mem_insert.mp h_pair with h_eq | h_sing
        · exact Or.inl (hv_inj h_eq)
        · exact Or.inr (hv_inj (Finset.mem_singleton.mp h_sing))
    rcases h1 with hij | hij1
    · exact hij
    · rcases h2 with hi1j | hi1j1
      · exact False.elim (no_two_cycle i j hij1 hi1j)
      · exact step_cancel hi1j1
  · intro i
    exact ⟨hv_mem i, Finset.subset_union_left⟩
  · intro i
    have hinter : q i ∩ q (i + 1) = insert (v (i + 1)) e := by
      ext x
      simp only [q, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hx1 with hxe | hxi | hxi1
        · exact Or.inr hxe
        · rcases hx2 with hxe | hxi1 | hxi2
          · exact Or.inr hxe
          · exact Or.inl hxi1
          · exact False.elim (no_two_cycle i (i + 1) (hv_inj (hxi.symm.trans hxi2)) rfl)
        · exact Or.inl hxi1
      · rintro (rfl | hxe)
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inl hxe, Or.inl hxe⟩
    rw [hinter, Finset.card_insert_of_notMem (hv_not (i + 1)), he]

end Conjectures.SteinerFourFiveTwentyOne.PairCycleLiftAux
