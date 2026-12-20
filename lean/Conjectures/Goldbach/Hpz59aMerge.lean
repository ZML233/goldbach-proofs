import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz59aMerge : (by
  classical
  exact
    ∀ (P T D : Finset ℕ),
      let ok := fun S : Finset ℕ => S ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x+y ∈ T → (x ∈ S ∨ y ∈ S)
      let safe := fun A : Finset ℕ => ∀ x ∈ A, ∀ y ∈ A, x+y ∉ T
      let N := fun A : Finset ℕ => (P \ D).filter (fun y => ∃ x ∈ A, x+y ∈ T)
      ok D →
      (∀ S : Finset ℕ, ok S → D.card ≤ S.card) →
      ∀ (I : Finset ℕ) (C : ℕ → Finset ℕ) (b : ℕ → ℕ),
        (∀ i ∈ I, ok (C i) ∧ (C i).card ≤ D.card + b i) →
        let U := I.biUnion (fun i => D \ C i)
        safe U → ∃ S : Finset ℕ, ok S ∧ D \ S = U ∧ S.card ≤ D.card + ∑ i ∈ I, b i) := by
  classical
  intro P T D ok safe N hD hmin I C b hc U hs
  have swap (A : Finset ℕ) (hs : safe A) : ok ((D \ A) ∪ N A) := by
    constructor
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact hD.1 (mem_sdiff.mp h).1
      · exact (mem_sdiff.mp (mem_filter.mp h).1).1
    · intro x hx y hy hxy
      by_cases lx : x ∈ D \ A
      · exact Or.inl (mem_union_left _ lx)
      by_cases ly : y ∈ D \ A
      · exact Or.inr (mem_union_left _ ly)
      have xa (xd : x ∈ D) : x ∈ A := by
        by_contra h
        exact lx (mem_sdiff.mpr ⟨xd,h⟩)
      have ya (yd : y ∈ D) : y ∈ A := by
        by_contra h
        exact ly (mem_sdiff.mpr ⟨yd,h⟩)
      rcases hD.2 x hx y hy hxy with xd | yd
      · have yn : y ∉ D := fun yd => hs x (xa xd) y (ya yd) hxy
        exact Or.inr (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hy,yn⟩, x, xa xd, hxy⟩))
      · have xn : x ∉ D := fun xd => hs x (xa xd) y (ya yd) hxy
        exact Or.inl (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hx,xn⟩, y, ya yd, by rwa [add_comm]⟩))
  have lower (A : Finset ℕ) (ha : A ⊆ D) (hs : safe A) : A.card ≤ (N A).card := by
    have h₁ := (hmin _ (swap A hs)).trans (card_union_le _ _)
    have h₂ := card_sdiff_add_card_eq_card ha
    omega
  have outside (S : Finset ℕ) (ho : ok S) : N (D \ S) ⊆ S \ D := by
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    obtain ⟨xd,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yp,yd⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(ho.2 x (hD.1 xd) y yp hxy).resolve_left xs,yd⟩
  have mono {A B : Finset ℕ} (hs : A ⊆ B) : N A ⊆ N B := by
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hp,x,hs hx,hxy⟩
  have meet (A B : Finset ℕ) : N (A ∩ B) ⊆ N A ∩ N B :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have join (A B : Finset ℕ) : N (A ∪ B) = N A ∪ N B := by
    apply Subset.antisymm _ (union_subset (mono subset_union_left) (mono subset_union_right))
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    rcases mem_union.mp hx with ha | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,x,ha,hxy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,x,hb,hxy⟩)
  have small {A B : Finset ℕ} (hs : safe B) (sub : A ⊆ B) : safe A :=
    fun x hx y hy => hs x (sub hx) y (sub hy)
  let W (J : Finset ℕ) := J.biUnion fun i => D \ C i
  have sub (J : Finset ℕ) : W J ⊆ D := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hi).1
  have aux (J : Finset ℕ) (hj : J ⊆ I) :
      (N (W J)).card ≤ (W J).card + ∑ i ∈ J, b i := by
    induction J using Finset.induction_on with
    | empty => simp [W,N]
    | @insert i J hi ih =>
      obtain ⟨hii,hj'⟩ := insert_subset_iff.mp hj
      have prev := ih hj'
      obtain ⟨ci,cb⟩ := hc i hii
      let A := D \ C i
      have one : (N A).card ≤ A.card + b i := by
        have u := card_le_card (outside (C i) ci)
        have hu := card_sdiff_add_card (C i) D
        have hv := card_sdiff_add_card D (C i)
        rw [union_comm] at hu
        unfold A
        omega
      have hsA : A ⊆ U :=
        fun x hx => mem_biUnion.mpr ⟨i,hii,hx⟩
      have hd : A ∩ W J ⊆ A := inter_subset_left
      have low := lower (A ∩ W J) (Subset.trans hd sdiff_subset)
        (small hs (Subset.trans hd hsA))
      have cov := card_le_card (meet A (W J))
      have card₁ := card_union_add_card_inter A (W J)
      have card₂ := card_union_add_card_inter (N A) (N (W J))
      have step : W (insert i J) = A ∪ W J := by
        simp only [W, A, Finset.biUnion_insert]
      rw [step, join, sum_insert hi]
      omega
  have ud : U ⊆ D := sub I
  refine ⟨(D \ U) ∪ N U, swap U hs, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨xd,xn⟩ := mem_sdiff.mp hx
      by_contra hu
      exact xn (mem_union_left _ (mem_sdiff.mpr ⟨xd,hu⟩))
    · intro hx
      refine mem_sdiff.mpr ⟨ud hx, ?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).2 hx
      · exact (mem_sdiff.mp (mem_filter.mp h).1).2 (ud hx)
  · have hn : (N U).card ≤ U.card + ∑ i ∈ I, b i := aux I (Subset.rfl)
    have htot := card_sdiff_add_card_eq_card ud
    exact (card_union_le _ _).trans (by omega)
