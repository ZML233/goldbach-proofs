import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
private theorem pas_sum {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m)
    (v : Fin m → ZMod 2) (hv : ∀ j, v j = if j.val ∈ S then 1 else 0)
    (f : ℕ → ℕ) :
    (∑ j, (f j.val : ZMod 2) * v j) = ((∑ j ∈ S, f j : ℕ) : ZMod 2) := by
  simp only [hv, mul_ite, mul_one, mul_zero, ← sum_filter, Nat.cast_sum]
  refine sum_bij (fun j _ => j.val) (fun j hj => (mem_filter.mp hj).2)
    (fun i _ j _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨⟨i,mem_range.mp (h hi)⟩, mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem Conjectures.TriangleLogSaving.PasCut1 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let ker := fun n => ((Finset.range (m n)).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0)
∀ (n : ℕ) (V : Finset ℕ),
  (ker n).card = 2 → V ∈ ker n → Odd V.card →
  ∀ (F : Finset ℕ),
    (∀ (x y : Fin (m n) → ZMod 2),
      (∀ q ∈ rows n,
        (∑ j : Fin (m n), (bit q j.val : ZMod 2) * x j) =
        (∑ j : Fin (m n), (bit q j.val : ZMod 2) * y j)) →
      (∀ j : Fin (m n), j.val ∈ F → x j = y j) →
      (∑ j : Fin (m n), x j) = (∑ j : Fin (m n), y j)) ↔
    ¬ Disjoint V F) := by

  classical
  intro rows bit m ker n V hcard hV hodd F
  have hVs := mem_powerset.mp (mem_filter.mp hV).1
  have hne : (∅ : Finset ℕ) ≠ V := by
    intro e
    rw [← e,card_empty] at hodd
    exact (by decide : ¬ Odd 0) hodd
  have he : ∅ ∈ ker n := by simp [ker]
  have hk : ({∅,V} : Finset (Finset ℕ)) = ker n := by
    apply eq_of_subset_of_card_le
    · intro S hS
      simp only [mem_insert,mem_singleton] at hS
      rcases hS with rfl|rfl <;> assumption
    · rw [card_pair_eq_two_iff.mpr hne,hcard]
  constructor
  · intro H hd
    let v : Fin (m n) → ZMod 2 := fun i => if i.val ∈ V then 1 else 0
    have hv := pas_sum hVs v (fun i => rfl)
    have hr (q : ℕ) (hq : q ∈ rows n) :
        (∑ j, (bit q j.val : ZMod 2) * v j) = (∑ j : Fin (m n), (bit q j.val : ZMod 2) * 0) := by
      rw [hv (bit q)]
      simp only [mul_zero,sum_const_zero,ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero ((mem_filter.mp hV).2 q hq)
    have e := H v (fun _ => 0) hr (fun j hj => ite_eq_right (fun h => disjoint_left.mp hd h hj))
    have one : (∑ j, v j) = 1 := by
      have ev : (∑ j, v j) = (V.card : ZMod 2) := by simpa using hv (fun _ => 1)
      exact ev.trans hodd.natCast_zmod_two
    rw [one,sum_const_zero] at e
    exact one_ne_zero e
  · intro h x y hr hf
    let S := (univ.filter (fun i : Fin (m n) => x i ≠ y i)).image Fin.val
    have hs (i : Fin (m n)) : i.val ∈ S ↔ x i ≠ y i := by
      simp [S, Fin.val_inj]
    have hsub : S ⊆ range (m n) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr j.isLt
    have heq (j : Fin (m n)) : x j - y j = if j.val ∈ S then 1 else 0 := by
      simp only [hs]
      exact (show ∀ a b : ZMod 2, a-b = if a ≠ b then 1 else 0 by decide) _ _
    have hmem : S ∈ ker n := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hsub, ?_⟩
      intro q hq
      apply Nat.mod_eq_zero_of_dvd
      rw [← ZMod.natCast_eq_zero_iff, ← pas_sum hsub (fun j => x j-y j) heq (bit q)]
      simp only [mul_sub,sum_sub_distrib,hr q hq,sub_self]
    rw [← hk, mem_insert,mem_singleton] at hmem
    rcases hmem with h0|h1
    · apply sum_congr rfl
      intro i _
      by_contra hn
      have := (hs i).mpr hn
      simp [h0] at this
    · apply (h ?_).elim
      rw [← h1]
      apply disjoint_left.mpr
      intro i hi hiF
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2 (hf j hiF)
