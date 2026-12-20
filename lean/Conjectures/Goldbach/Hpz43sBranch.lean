import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order

open Finset
set_option maxHeartbeats 650000 in

theorem Conjectures.Goldbach.Hpz43sBranch : (by
  classical
  exact
    ∀ (T : Finset ℤ) (a b x : ℤ) (p q : ℤ → ℚ),
      x ∈ T → x+x ≠ a → x+x ≠ b →
      (∀ y ∈ T, 0 ≤ p y ∧ 0 ≤ q y) →
      let N := (T.erase x).filter (fun y => x+y = a ∨ x+y = b)
      let Z := fun U : Finset ℤ =>
        ∑ S ∈ U.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i+j ≠ a ∧ i+j ≠ b),
          (∏ i ∈ S, p i) * ∏ j ∈ U \ S, q j
      Z T = q x * Z (T.erase x) + p x * (∏ j ∈ N, q j) * Z (T.erase x \ N)) := by
  classical
  intro T a b x p q hx ha hb _ N Z
  let G := fun S : Finset ℤ => ∀ i ∈ S, ∀ j ∈ S, i+j ≠ a ∧ i+j ≠ b
  let F := fun U : Finset ℤ => U.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i+j ≠ a ∧ i+j ≠ b)
  let wt := fun (U S : Finset ℤ) => (∏ i ∈ S, p i) * ∏ j ∈ U \ S, q j
  let U := T.erase x
  let V := U \ N
  have mf (D S : Finset ℤ) : S ∈ F D ↔ S ⊆ D ∧ G S := by
    simp only [F,G,mem_filter,mem_powerset]
  have nox (S : Finset ℤ) (hs : S ∈ F V) : x ∉ S := by
    intro he
    exact (mem_erase.mp (mem_sdiff.mp (((mf V S).mp hs).1 he)).1).1 rfl
  change (∑ S ∈ F T, wt T S) = q x * (∑ S ∈ F U, wt U S) +
    p x * (∏ j ∈ N, q j) * ∑ S ∈ F V, wt V S
  rw [← sum_filter_not_add_sum_filter (F T) (fun S => x ∈ S) (wt T), mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · have eq : (F T).filter (fun S => x ∉ S) = F U := by
      ext S
      simp only [mem_filter,mf,U,Finset.subset_iff,mem_erase]
      grind only
    rw [eq]
    apply sum_congr rfl
    intro S hs
    have hsub := ((mf U S).mp hs).1
    have hxu : x ∉ U := notMem_erase _ _
    have hxs : x ∉ S := fun hs' => hxu (hsub hs')
    have he : T \ S = insert x (U \ S) := by
      ext i
      simp only [U,mem_sdiff,mem_insert,mem_erase]
      grind only
    unfold wt
    rw [he,prod_insert (fun h => hxu (mem_sdiff.mp h).1)]
    ac_rfl
  · symm
    refine sum_bij' (fun S _ => insert x S) (fun S _ => S.erase x) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨sub,good⟩ := (mf V S).mp hs
      refine mem_filter.mpr ⟨(mf T _).mpr ⟨insert_subset hx
        ((sub.trans sdiff_subset).trans (erase_subset _ _)),?_⟩,mem_insert_self _ _⟩
      have far (j : ℤ) (hj : j ∈ S) : x+j ≠ a ∧ x+j ≠ b := by
        obtain ⟨hu,hn⟩ := mem_sdiff.mp (sub hj)
        exact ⟨fun h => hn (mem_filter.mpr ⟨hu,Or.inl h⟩),
          fun h => hn (mem_filter.mpr ⟨hu,Or.inr h⟩)⟩
      intro i hi j hj
      rcases mem_insert.mp hi with rfl | his <;> rcases mem_insert.mp hj with rfl | hjs
      · exact ⟨ha,hb⟩
      · exact far j hjs
      · rw [add_comm]
        exact far i his
      · exact good i his j hjs
    · intro S hs
      obtain ⟨hf,hxs⟩ := mem_filter.mp hs
      obtain ⟨sub,good⟩ := (mf T S).mp hf
      refine (mf V _).mpr ⟨?_,fun i hi j hj => good i (mem_erase.mp hi).2 j (mem_erase.mp hj).2⟩
      intro i hi
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,sub his⟩,?_⟩
      intro hn
      exact (mem_filter.mp hn).2.elim (good x hxs i his).1 (good x hxs i his).2
    · exact fun S hs => erase_insert (nox S hs)
    · exact fun S hs => insert_erase (mem_filter.mp hs).2
    · intro S hs
      have sub := ((mf V S).mp hs).1
      have he : T \ insert x S = N ∪ (V \ S) := by
        ext i
        have h1 : i ∈ N → i ∈ U := fun h => (mem_filter.mp h).1
        have h2 : i ∈ S → i ∉ N := fun h => (mem_sdiff.mp (sub h)).2
        simp only [V,U,mem_sdiff,mem_union,mem_insert,mem_erase] at h1 ⊢
        grind only
      have hd : Disjoint N (V \ S) := disjoint_left.mpr fun i hi h =>
        (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi
      unfold wt
      rw [he,prod_union hd,prod_insert (nox S hs)]
      ac_rfl
