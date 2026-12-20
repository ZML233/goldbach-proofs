import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz43mCurvature : (by
  classical
  exact
    ∀ (A : Finset ℕ) (k : ℕ), 0 < k →
      let W := fun n => A.filter (fun i => ∀ j < n, i+j ∈ A)
      let E := (W k).filter (fun i => (i = 0 ∨ i-1 ∉ A) ∧ i+k ∉ A)
      (W k).card + (W (k+2)).card = 2 * (W (k+1)).card + E.card) := by
  classical
  intro A k hk W E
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
  have eq : R k = E ∪ (R (k+1)).image Nat.succ := by
    ext i
    simp only [R,W,E,mem_union,mem_image,mem_filter]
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
  have hd : Disjoint E ((R (k+1)).image Nat.succ) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hx := (mem_filter.mp hi).2.1
    have hy := (mem_filter.mp (mem_filter.mp hj).1).1
    simp [hy] at hx
  have h := recu k
  rw [eq,card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective] at h
  have h' := recu (k+1)
  rw [show k+1+1=k+2 by omega] at h'
  omega