import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz59sInside : (by
  classical
  exact
    ∀ (S : Finset (ℕ × ℕ)) (K : Finset ℕ),
      let V := fun e : ℕ × ℕ => ({e.1,e.2} : Finset ℕ)
      (∀ e ∈ S, e.1 < e.2 ∧ e.2 - e.1 ∉ K) →
      (∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (V e) (V f)) →
      let U := S.biUnion V
      let c := ((U.product U).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ∈ K)).card
      let d := 2 * S.card * (S.card - 1)
      c ≤ d ∧ (c = d ↔ (∀ e ∈ S, ∀ f ∈ S, e ≠ f →
        ∀ x ∈ V e, ∀ y ∈ V f, Nat.dist x y ∈ K))) := by
  intro S K V ht hd U c d
  let T := (U ×ˢ U).filter fun p => p.1 < p.2
  let E := (U ×ˢ U).filter fun p => p.1 < p.2 ∧ p.2 - p.1 ∈ K
  have vs : ∀ e ∈ S, (V e).card = 2 := by
    intro e he
    simp [V, (ht e he).1.ne]
  have us : U.card = 2*S.card := by
    have hd' : (S : Set (ℕ × ℕ)).PairwiseDisjoint V := fun _ h _ k hne => hd _ h _ k hne
    dsimp only [U]
    rw [card_biUnion hd', sum_congr rfl vs, sum_const,smul_eq_mul,mul_comm]
  have ts : T.card = S.card + d := by
    dsimp only [T,d]
    rw [card_product_filter_lt,us,Nat.choose_two_right,Nat.mul_sub_one,
      Nat.mul_sub_one]
    have h : 2*S.card*(2*S.card) = 2*(2*S.card*S.card) := by ring
    have he : 2*S.card ≤ 2*S.card*S.card := by
      by_cases h0 : S.card = 0
      · simp [h0]
      · exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have tsu : S ⊆ T := by
    intro e he
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_biUnion.mpr ⟨e,he,by simp [V]⟩,mem_biUnion.mpr ⟨e,he,by simp [V]⟩⟩,(ht e he).1⟩
  have diff : (T \ S).card = d := by rw [card_sdiff_of_subset tsu,ts]; omega
  have sub : E ⊆ T \ S := by
    intro p hp
    obtain ⟨hU,hl,hK⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU,hl⟩,fun hs => (ht p hs).2 hK⟩
  have unique : ∀ e ∈ S, ∀ f ∈ S, ∀ a ∈ V e, a ∈ V f → e = f := by
    intro e he f hf a ha hb
    by_contra h
    exact disjoint_left.mp (hd e he f hf h) ha hb
  refine ⟨(card_le_card sub).trans diff.le,?_,?_⟩
  · intro heq
    have eq : E = T \ S := eq_of_subset_of_card_le sub (by rw [diff]; exact heq.ge)
    have good : ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
        ∀ x ∈ V e, ∀ y ∈ V f, x < y → y-x ∈ K := by
      intro e he f hf hne x hx y hy hxy
      have hp : (x,y) ∈ T := mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_biUnion.mpr ⟨e,he,hx⟩,mem_biUnion.mpr ⟨f,hf,hy⟩⟩,hxy⟩
      have hn : (x,y) ∉ S := by
        intro h
        have h1 := unique e he (x,y) h x hx (by simp [V])
        have h2 := unique f hf (x,y) h y hy (by simp [V])
        exact hne (h1.trans h2.symm)
      have hm : (x,y) ∈ E := eq.symm ▸ mem_sdiff.mpr ⟨hp,hn⟩
      exact (mem_filter.mp hm).2.2
    intro e he f hf hne x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · rw [Nat.dist_eq_sub_of_le h.le]
      exact good e he f hf hne x hx y hy h
    · subst y
      exact False.elim (hne (unique e he f hf x hx hy))
    · rw [Nat.dist_eq_sub_of_le_right h.le]
      exact good f hf e he hne.symm y hy x hx h
  · intro hall
    have rev : T \ S ⊆ E := by
      rintro ⟨x,y⟩ hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      obtain ⟨hu,hxy⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hu
      obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
      obtain ⟨f,hf,hyf⟩ := mem_biUnion.mp hy
      change x < y at hxy
      have hne : e ≠ f := by
        rintro rfl
        simp only [V,mem_insert,mem_singleton] at hxe hyf
        have hl := (ht e he).1
        have eq : (x,y) = e := Prod.ext (by omega) (by omega)
        exact hn (eq.symm ▸ he)
      have hh := hall e he f hf hne x hxe y hyf
      rw [Nat.dist_eq_sub_of_le hxy.le] at hh
      exact mem_filter.mpr ⟨hu,hxy,hh⟩
    change E.card = d
    rw [Subset.antisymm sub rev,diff]
