import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Basic
open Finset

theorem Conjectures.Goldbach.Hpz84aMove : (by
  classical
  exact
    ∀ (n : ℕ) (l u : ℕ → ℕ → ℕ),
      let P := fun (A : Finset ℕ) i => (A ∩ Finset.range i).card
      let F := fun A : Finset ℕ => A ⊆ Finset.range n ∧
        ∀ i j : ℕ, i < j → j ≤ n → P A i + l i j ≤ P A j ∧ P A j ≤ P A i + u i j
      let free := fun k : ℕ => ∀ A B, F A → F B → A.card = k → B.card = k →
        ∀ i j : ℕ, i < j → j < n → P A i ≠ P B i →
          ∃ C, F C ∧ C.card = k ∧ P C j + P A i ≠ P A j + P C i
      ∀ k, free k → ∀ A B, F A → F B → A.card = k → B.card = k →
        B.sum id < A.sum id →
        ∃ i : ℕ, i+1 ∈ A ∧ i ∉ A ∧ F (insert i (A.erase (i+1)))) := by
  classical
  intro n l u P F free k hf A B ha hb ca cb lt
  have step (S : Finset ℕ) (i : ℕ) :
      P S (i+1) = P S i + if i ∈ S then 1 else 0 := by
    unfold P
    rw [range_add_one]
    by_cases h : i ∈ S
    · rw [show S ∩ insert i (range i) = insert i (S ∩ range i) from by
            ext x; simp; grind,card_insert_of_notMem (by simp),ite_eq_left h]
    · rw [show S ∩ insert i (range i) = S ∩ range i from by
            ext x; simp; grind, ite_eq_right h,Nat.add_zero]
  have pref (S : Finset ℕ) (s : S ⊆ range n) :
      (∑ i ∈ range n, P S i) + S.sum id + S.card = S.card * n := by
    have r (i : ℕ) : P S i = ∑ a ∈ S, if a < i then 1 else 0 := by
      rw [← sum_filter,← card_eq_sum_ones]
      unfold P
      congr 1
      ext; simp
    simp_rw [r]
    rw [sum_comm,card_eq_sum_ones,← sum_add_distrib,← sum_add_distrib]
    rw [← card_eq_sum_ones,show S.card * n = ∑ _ ∈ S, n from by simp]
    apply sum_congr rfl
    intro a h
    rw [← sum_filter,← card_eq_sum_ones,show (range n).filter (fun i => a < i) = Ico (a+1) n by
      ext; simp; omega,Nat.card_Ico]
    have := mem_range.mp (s h)
    simp only [id_eq];omega
  let U := (range n).powerset.filter (fun C => F C ∧ C.card=k)
  have mem (C) (h : F C) (c : C.card=k) : C ∈ U := mem_filter.mpr ⟨mem_powerset.mpr h.1,h,c⟩
  let D := (range n).filter (fun j => P A j < P B j)
  have ne : D.Nonempty := by
    have := pref B hb.1
    have la := pref A ha.1
    rw [ca] at la
    rw [cb] at this
    obtain ⟨j,m,h⟩ := exists_lt_of_sum_lt (show (∑ i ∈ range n, P A i) < ∑ i ∈ range n, P B i by omega)
    exact ⟨j,mem_filter.mpr ⟨m,h⟩⟩
  have cap (j : ℕ) : P A j ≤ k := (card_le_card inter_subset_left).trans ca.le
  let z := fun j C => P C j + (k - P A j)
  obtain ⟨i,mi,maxi⟩ := exists_max_image D (fun j => ∑ C ∈ U, z j C) ne
  obtain ⟨h,g⟩ := mem_filter.mp mi
  have hn := mem_range.mp h
  have no (j : ℕ) (jn : j ≤ n) (ji : j ≠ i)
      (le : ∀ C, F C → P C i + P A j ≤ P C j + P A i) : False := by
    have p := le B hb
    have gj : P A j < P B j := by omega
    have jn' : j < n := by
      by_contra e
      obtain rfl : j=n := by omega
      simp only [P,inter_eq_left.mpr ha.1,inter_eq_left.mpr hb.1,ca,cb] at gj
      omega
    have w : ∃ C, F C ∧ C.card=k ∧ P C i + P A j ≠ P C j + P A i := by
      rcases lt_or_gt_of_ne ji with e|e
      · obtain ⟨C,r,s,t⟩ := hf A B ha hb ca cb j i e hn gj.ne
        exact ⟨C,r,s,by omega⟩
      obtain ⟨C,r,s,t⟩ := hf A B ha hb ca cb i j e jn' g.ne
      exact ⟨C,r,s,by omega⟩
    obtain ⟨C,r,s,t⟩ := w
    apply (maxi j (mem_filter.mpr ⟨mem_range.mpr jn',gj⟩)).not_gt
    apply sum_lt_sum
    · intro X x
      have := le X (mem_filter.mp x).2.1
      have aa := cap i; have bb := cap j; unfold z;omega
    · refine ⟨C,mem C r s,?_⟩
      have := le C r
      have aa := cap i; have bb := cap j; unfold z;omega
  have iz : i ≠ 0 := by intro e; simp [P,e] at g
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
  simp only [Nat.succ_eq_add_one] at no hn
  have inA : a+1 ∈ A := by
    by_contra b
    apply no (a+2) (by omega) (by omega)
    intro C _
    rw [step C (a+1),step A (a+1),ite_eq_right b]
    omega
  have outA : a ∉ A := by
    intro b
    apply no a (by omega) (by omega)
    intro C _
    rw [step C a,step A a,ite_eq_left b]
    split <;> omega
  let T := insert a (A.erase (a+1))
  have delta (j : ℕ) : P T j = P A j + if j=a+1 then 1 else 0 := by
    have ins (S : Finset ℕ) (x) (h : x ∉ S) :
        P (insert x S) j = P S j + if x < j then 1 else 0 := by
      unfold P
      by_cases e : x < j
      · rw [show insert x S ∩ range j = insert x (S ∩ range j) by ext; simp; grind,
          card_insert_of_notMem (by simp [h]),ite_eq_left e]
      rw [show insert x S ∩ range j = S ∩ range j by ext; simp; grind,ite_eq_right e,Nat.add_zero]
    have y := ins (A.erase (a+1)) (a+1) (notMem_erase _ _)
    rw [insert_erase inA] at y
    unfold T
    rw [ins _ _ (by simp [outA]),y]
    split_ifs <;> omega
  refine ⟨a,inA,outA,insert_subset (mem_range.mpr (by omega)) ((erase_subset _ _).trans ha.1),?_⟩
  intro i j ij jn
  have h := ha.2 i j ij jn
  rw [delta,delta]
  by_cases e : i=a+1
  · subst i
    have x : P A (a+1)+l (a+1) j ≠ P A j := by
      intro r
      apply no j jn (by omega)
      intro C H
      have := H.2 _ _ ij jn
      omega
    split_ifs <;> omega
  by_cases f : j=a+1
  · subst j
    have x : P A (a+1) ≠ P A i+u i (a+1) := by
      intro r
      apply no i (by omega) (by omega)
      intro C H
      have := H.2 _ _ ij jn
      omega
    split_ifs <;> omega
  split_ifs <;> omega
