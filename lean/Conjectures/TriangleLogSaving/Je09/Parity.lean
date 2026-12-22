import Conjectures.TriangleLogSaving.Je09.Sums
import Conjectures.TriangleLogSaving.Je09.Geometry

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset

variable {L : Layout} {a b x : Pos} {i r t : ℕ}

lemma region_nonempty (ha : a ∈ readers L) : (region L a).Nonempty := by
  obtain ⟨i,r,hi,hr,hv,rfl⟩ := reader_rep ha
  obtain ⟨x,hx,hb⟩ := (row_info hr).2.1
  have hd := (row_col hr hx).1
  have he := ((row_info hr).1 x hx).2.2
  have hm : (i,x) ∈ pts L := by
    refine point_iff.mpr ⟨hi,hd,?_⟩
    unfold entry at he
    unfold includes at hv
    unfold accepts
    omega
  exact ⟨(i,x),(here hm hr).mpr hx⟩

lemma region_inj (L : Layout) : Set.InjOn (region L) (readers L : Set Pos) := by
  intro a ha b hb he
  obtain ⟨⟨i,x⟩,hx⟩ := region_nonempty ha
  have hy : (i,x) ∈ region L b := he ▸ hx
  obtain ⟨ea,hr⟩ := locate hx
  obtain ⟨eb,ht⟩ := locate hy
  have hd := region_sub L a hx
  have eq : atRow i a = atRow i b := by
    apply distinguish (pt_mem hd) hr ht
    intro y h
    have hm : (i,y) ∈ pts L := by
      rcases h with h|⟨h1,h2,h3⟩
      · exact main_pt (pt_block hd) h
      have hv : accepts L i x := pt_ok hd
      refine point_iff.mpr ⟨pt_block hd,mem_range.mpr (by omega),?_⟩
      unfold accepts at hv ⊢
      omega
    have h1 := here hm (at_valid ha i)
    have h2 := here hm (at_valid hb i)
    rw [← ea,he] at h1
    rw [← eb] at h2
    exact h1.symm.trans h2
  exact ea.trans ((congrArg (link i) eq).trans eb.symm)

lemma local_even {A : Finset ℕ} (hs : A ⊆ D) (hr : r ∈ I)
    (h : Even ((R r) ∩ A).card) (i : ℕ) :
    Even (∑ x ∈ A, if link i r ∈ column (i,x) then 1 else (0 : ℕ)) := by
  have eq : A.filter (fun x => link i r ∈ column (i,x)) = R r ∩ A := by
    ext x
    rw [mem_filter,mem_inter]
    constructor
    · rintro ⟨hx,hc⟩
      obtain ⟨s,hs',he⟩ := mem_image.mp hc
      have e : s = r := link_inj i he
      subst s
      exact ⟨(col_row (hs hx) hs').2,hx⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx',mem_image_of_mem _ (row_col hr hx).2⟩
  rw [← sum_filter,eq]
  simpa using h

lemma even_link (hr : r ∈ I) (i m : ℕ) (L : Layout) :
    Even (∑ x ∈ fiber L i,
      if link i r ∈ column (i,x) ∧ i < m ∧ x < 1126 then 1 else (0 : ℕ)) := by
  by_cases hi : i < m
  · have aux (A : Finset ℕ) (h : ∀ x ∈ A, x < 1126) (hp : Even (R r ∩ A).card) :
        Even (∑ x ∈ A, if link i r ∈ column (i,x) ∧ i < m ∧ x < 1126 then 1 else (0 : ℕ)) := by
      have ha : A ⊆ D := fun x hx => mem_range.mpr (by have := h x hx; omega)
      have eq (x : ℕ) (hx : x ∈ A) :
          (if link i r ∈ column (i,x) ∧ i < m ∧ x < 1126 then 1 else (0 : ℕ)) =
          if link i r ∈ column (i,x) then 1 else 0 := by simp [hi,h x hx]
      rw [sum_congr rfl eq]
      exact local_even ha hr hp i
    rw [sum_fiber]
    apply Even.add
    · apply Even.add
      · apply aux _ (fun x hx => by have := mem_range.mp hx; omega)
        rw [Nat.even_iff,show R r ∩ range 1120 = (R r).filter (fun x => x < 1120)
          from by ext; simp]
        exact (row_info hr).2.2.2.1
      · split
        · apply aux _ (fun x hx => (mem_Ico.mp hx).2)
          rw [Nat.even_iff,show R r ∩ Ico 1120 1126 =
            (R r).filter (fun x => 1120 ≤ x ∧ x < 1126) from by ext; simp]
          exact (row_info hr).2.2.2.2
        · exact ⟨0,rfl⟩
    · simp
  · simp [hi]

lemma even_region (ha : a ∈ readers L) (m : ℕ) :
    Even ((region L a ∩ marked L m).card) := by
  let f (z : Pos) : ℕ := if a ∈ column z ∧ z.1 < m ∧ z.2 < 1126 then 1 else 0
  have eq : (region L a ∩ marked L m).card = ∑ z ∈ pts L, f z := by
    unfold f
    rw [← sum_filter]
    have h : region L a ∩ marked L m = (pts L).filter
        (fun z => a ∈ column z ∧ z.1 < m ∧ z.2 < 1126) := by
      ext
      simp only [mem_inter,region_mem,marked,mem_filter]
      tauto
    simp [h]
  rw [eq,sum_pts]
  apply even_sum
  intro i hi
  by_cases h : a = link i (atRow i a)
  · have h' := even_link (at_valid ha i) i m L
    rw [← h] at h'
    exact h'
  · suffices (∑ x ∈ fiber L i, f (i,x)) = 0 by rw [this]; exact ⟨0,rfl⟩
    apply sum_eq_zero
    intro x hx
    have ht : a ∉ column (i,x) := by
      intro h'
      obtain ⟨r,hr,he⟩ := mem_image.mp h'
      apply h
      change link i r = a at he
      rw [← he,pull_row]
    simp [f,ht]

end TLS09
