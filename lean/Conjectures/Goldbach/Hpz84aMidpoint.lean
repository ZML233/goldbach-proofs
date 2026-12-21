import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
open Finset

theorem Conjectures.Goldbach.Hpz84aMidpoint : (by
  classical
  exact
    ∀ (n : ℕ) (l u : ℕ → ℕ → ℕ),
      let P := fun (A : Finset ℕ) i => (A ∩ Finset.range i).card
      let F := fun A : Finset ℕ => A ⊆ Finset.range n ∧
        ∀ i j : ℕ, i < j → j ≤ n → P A i + l i j ≤ P A j ∧ P A j ≤ P A i + u i j
      ∀ A B, F A → F B →
        ∃ C D, F C ∧ F D ∧ C ∪ D = A ∪ B ∧ C ∩ D = A ∩ B ∧
          ∀ i ≤ n, P C i = (P A i + P B i)/2 ∧ P C i + P D i = P A i + P B i) := by
  classical
  intro n l u P F A B ha hb
  have step (S : Finset ℕ) (i : ℕ) :
      P S (i+1) = P S i + if i ∈ S then 1 else 0 := by
    unfold P
    rw [range_add_one]
    by_cases h : i ∈ S
    · rw [show S ∩ insert i (range i) = insert i (S ∩ range i) from by
            ext x; simp; grind,card_insert_of_notMem (by simp),if_pos h]
    · rw [show S ∩ insert i (range i) = S ∩ range i from by
            ext x; simp; grind, if_neg h,Nat.add_zero]
  let U := A ∪ B
  let T := fun i => P A i + P B i
  let S := fun r : ℕ => U.filter (fun i => (T i + r)/2 < (T (i+1)+r)/2)
  have count (r : ℕ) (hr : r ≤ 1) (i : ℕ) : P (S r) i = (T i+r)/2 := by
    induction i with
    | zero => simp [P,T]; omega
    | succ i ih =>
      rw [step,ih]
      simp only [S,mem_filter,U,mem_union,T,step A,step B]
      split_ifs <;> first | omega | grind
  have feas (r : ℕ) (hr : r ≤ 1) : F (S r) := by
    refine ⟨(filter_subset _ _).trans (union_subset ha.1 hb.1),?_⟩
    intro i j ij jn
    obtain ⟨a,b⟩ := ha.2 i j ij jn
    obtain ⟨c,d⟩ := hb.2 i j ij jn
    rw [count r hr,count r hr]
    unfold T
    omega
  have coins (i : ℕ) : (if i ∈ S 0 then 1 else 0) + (if i ∈ S 1 then 1 else 0) =
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) := by
    have h (j : ℕ) : P (S 0) j + P (S 1) j = T j := by
      rw [count 0 (by decide),count 1 (by decide)]
      omega
    have x := h (i+1)
    simp only [T,step] at x
    have y := h i
    unfold T at y
    omega
  refine ⟨S 0,S 1,feas 0 (by decide),feas 1 (by decide),?_,?_,?_⟩
  · ext i; rw [mem_union,mem_union]; have := coins i; split_ifs at this <;> grind
  · ext i; rw [mem_inter,mem_inter]; have := coins i; split_ifs at this <;> grind
  intro i hi
  rw [count 0 (by decide),count 1 (by decide)]
  unfold T
  omega
