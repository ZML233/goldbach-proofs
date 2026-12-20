import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz43mShortfall : (by
  classical
  exact
    ∀ (A : Finset ℕ) (n k : ℕ), A ⊆ Finset.range n → 0 < k →
      let W := fun m => A.filter (fun i => ∀ j < m, i+j ∈ A)
      let E := fun m => (W m).filter (fun i => (i = 0 ∨ i-1 ∉ A) ∧ i+m ∉ A)
      let D := A.filter (fun i => i+1 < n ∧ i+1 ∉ A)
      A.card + (∑ m ∈ Finset.Ico 1 k, (k-1-m) * (E m).card) =
        (W k).card + (k-1) * (D.card + if n-1 ∈ A then 1 else 0)) := by
  classical
  intro A n k ha hk W E D
  let R := fun m => (W m).filter (fun i => i+m ∉ A)
  have recu (m) : (W m).card = (W (m+1)).card + (R m).card := by
    have eq : W (m+1) = (W m).filter (fun i => i+m ∈ A) := by
      ext i
      simp only [W,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2 m (by omega)⟩,
        fun h => ⟨h.1.1,fun j hj => by
          rcases lt_or_eq_of_le (show j ≤ m by omega) with h'|rfl
          · exact h.1.2 j h'
          exact h.2⟩⟩
    rw [eq]
    exact (card_filter_add_card_filter_not (s:=W m) (fun i => i+m ∈ A)).symm
  have step (k : ℕ) (hk : 0 < k) : (R k).card = (E k).card + (R (k+1)).card := by
    have eq : R k = (E k) ∪ (R (k+1)).image Nat.succ := by
      ext i
      simp only [R,E,W,mem_union,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨hi,hw⟩,ht⟩
        by_cases he : i=0 ∨ i-1 ∉ A
        · exact Or.inl ⟨⟨hi,hw⟩,he,ht⟩
        push Not at he
        refine Or.inr ⟨i-1,⟨⟨he.2,?_⟩,by rwa [show i-1+(k+1)=i+k by omega]⟩,by omega⟩
        rintro (_|j) hj
        · exact he.2
        rw [show i-1+j.succ=i+j by omega]
        exact hw _ (by omega : j < k)
      rintro (h|⟨j,⟨⟨hj,hw⟩,ht⟩,rfl⟩)
      · exact ⟨h.1,h.2.2⟩
      refine ⟨⟨hw 1 (by omega),fun l hl => ?_⟩,by rwa [show j.succ+k=j+(k+1) by omega]⟩
      rw [show j.succ+l=j+(l+1) by omega]
      exact hw _ (by omega)
    have hd : Disjoint (E k) ((R (k+1)).image Nat.succ) := by
      apply disjoint_left.mpr
      intro i hi h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hx := (mem_filter.mp hi).2.1
      have hy := (mem_filter.mp (mem_filter.mp hj).1).1
      simp [hy] at hx
    rw [eq,card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective]
  have one : W 1 = A := by
    ext i
    simp [W]
  have last : (R 1).card = D.card + if n-1 ∈ A then 1 else 0 := by
    let U := (R 1).filter (fun i => i+1 < n)
    have hu : U = D := by
      ext i
      simp only [U,R,one,D,mem_filter]
      tauto
    have hv : (R 1).filter (fun i => ¬i+1 < n) = ({n-1} : Finset ℕ).filter (fun i => i ∈ A) := by
      ext i
      simp only [R,one,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨hi,_⟩,hh⟩
        have := mem_range.mp (ha hi)
        exact ⟨by omega,hi⟩
      rintro ⟨rfl,hi⟩
      exact ⟨⟨hi,fun h => by have := mem_range.mp (ha h);omega⟩,by omega⟩
    have eq := card_filter_add_card_filter_not (s:=R 1) (fun i => i+1 < n)
    rw [hv,show (R 1).filter (fun i => i+1 < n) = D from hu] at eq
    rw [← eq]
    by_cases he : n-1 ∈ A <;> simp [filter_singleton,he]
  have aux (l : ℕ) (hl : 1 ≤ l) :
      A.card + (∑ m ∈ Ico 1 l, (l-1-m)*(E m).card) =
        (W l).card+(l-1)*(R 1).card ∧
      (∑ m ∈ Ico 1 l, (E m).card)+(R l).card = (R 1).card := by
    induction l,hl using Nat.le_induction with
    | base => simp [one]
    | succ l hl ih =>
      have hs := step l hl
      have hw := recu l
      rw [sum_Ico_succ_top hl,sum_Ico_succ_top hl]
      have hsum : (∑ m ∈ Ico 1 l, (l+1-1-m)*(E m).card) =
          (∑ m ∈ Ico 1 l, (l-1-m)*(E m).card) + ∑ m ∈ Ico 1 l, (E m).card := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro m hm
        have := mem_Ico.mp hm
        rw [show l+1-1-m=l-1-m+1 by omega,add_mul,one_mul]
      rw [hsum,show l+1-1-l=0 by omega,zero_mul,show l+1-1=l-1+1 by omega,add_mul,one_mul]
      omega
  rw [← last]
  exact (aux k hk).1
