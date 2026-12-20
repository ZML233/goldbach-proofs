import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

open Finset

theorem Conjectures.Goldbach.Hpz62aBasis : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (m q : ℕ), 0 < m → 0 < q → n ≤ m*q →
      let cover := fun H : Finset (ZMod n) => ∀ t : ZMod n, ∃ h ∈ H, ∃ k ∈ H, h-k = t
      (∃ H, cover H ∧ H.card + 1 ≤ m + q) ∧
      ∀ H, cover H → n + H.card ≤ H.card^2 + 1) := by
  intro n inst m q hm hq hbound
  classical
  dsimp only
  constructor
  · let L := (range m).image (fun i : ℕ => (i : ZMod n))
    let R := (Ico 1 q).image (fun j : ℕ => -((m*j : ℕ) : ZMod n))
    refine ⟨L ∪ R, ?_, ?_⟩
    · intro t
      let i := t.val % m
      let j := t.val / m
      have hi : i < m := Nat.mod_lt _ hm
      have hj : j < q := (Nat.div_lt_iff_lt_mul hm).mpr
        (t.val_lt.trans_le (by simpa [Nat.mul_comm] using hbound))
      have hcast : (i : ZMod n) + ((m*j : ℕ) : ZMod n) = t := by
        rw [← Nat.cast_add, show i + m*j = t.val from Nat.mod_add_div _ _, ZMod.natCast_zmod_val]
      have hL : (i : ZMod n) ∈ L := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
      have hR : -((m*j : ℕ) : ZMod n) ∈ L ∪ R := by
        by_cases hj0 : j = 0
        · apply mem_union_left
          exact mem_image.mpr ⟨0,mem_range.mpr hm,by simp [hj0]⟩
        · exact mem_union_right _ (mem_image.mpr ⟨j,mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0,hj⟩,rfl⟩)
      exact ⟨i,mem_union_left _ hL,_,hR,by simpa only [sub_neg_eq_add] using hcast⟩
    · have hL : L.card ≤ m := card_image_le.trans_eq (card_range m)
      have hR : R.card ≤ q-1 := card_image_le.trans_eq (Nat.card_Ico 1 q)
      have h := card_union_le L R
      omega
  · intro H hH
    have hpos : 0 < H.card := by
      obtain ⟨h,hh,_,_,_⟩ := hH 0
      exact card_pos.mpr ⟨h,hh⟩
    have hsub : (univ.erase (0 : ZMod n)) ⊆ H.offDiag.image (fun z => z.1-z.2) := by
      intro t ht
      obtain ⟨h,hh,k,hk,heq⟩ := hH t
      have hn : h ≠ k := by
        intro hz
        subst k
        rw [sub_self] at heq
        exact (ne_of_mem_erase ht) heq.symm
      exact mem_image.mpr ⟨(h,k),mem_offDiag.mpr ⟨hh,hk,hn⟩,heq⟩
    have hcnt := (card_le_card hsub).trans card_image_le
    rw [offDiag_card,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at hcnt
    have hm : H.card ≤ H.card * H.card := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left H.card (show 1 ≤ H.card by omega)
    have hn : 0 < n := NeZero.pos n
    rw [pow_two]
    omega
