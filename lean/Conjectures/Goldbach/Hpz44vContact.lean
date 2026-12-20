import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

theorem Conjectures.Goldbach.Hpz44vContact : (by
  classical
  exact
    ∀ (A : Finset (ℕ × ℕ)) (F : Finset ℕ) (n : ℕ),
      (∀ z ∈ A, z.1 < z.2 ∧ z.1 + z.2 = n) →
        (A.filter (fun z => z.1 ∈ F ∨ z.2 ∈ F)).card +
        (A.filter (fun z => z.1 ∈ F ∧ z.2 ∈ F)).card =
        (F ∩ (A.biUnion (fun z => {z.1, z.2}))).card) := by
  classical
  intro A F n hA
  set A₁ := A.filter (fun z => z.1 ∈ F)
  set A₂ := A.filter (fun z => z.2 ∈ F)
  have hunion : A.filter (fun z => z.1 ∈ F ∨ z.2 ∈ F) = A₁ ∪ A₂ := by
    ext z
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_union]
    exact and_or_left
  have hinter : A.filter (fun z => z.1 ∈ F ∧ z.2 ∈ F) = A₁ ∩ A₂ := by
    ext z
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hz, h1, h2⟩
      exact ⟨⟨hz, h1⟩, ⟨hz, h2⟩⟩
    · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hz, h1, h2⟩
  rw [hunion, hinter, Finset.card_union_add_card_inter]
  set I₁ := A₁.image Prod.fst
  set I₂ := A₂.image Prod.snd
  have hcard1 : I₁.card = A₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro z hz w hw hzw
    have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    have h1 := (hA z hzA).2
    have h2 := (hA w hwA).2
    exact Prod.ext hzw (by omega)
  have hcard2 : I₂.card = A₂.card := by
    refine Finset.card_image_of_injOn ?_
    intro z hz w hw hzw
    have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    have h1 := (hA z hzA).2
    have h2 := (hA w hwA).2
    exact Prod.ext (by omega) hzw
  have hdisj : Disjoint I₁ I₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨z, hz1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨w, hw2, hwx⟩
    have hz := hA z (Finset.mem_filter.mp hz1).1
    have hw := hA w (Finset.mem_filter.mp hw2).1
    omega
  have hrhs : F ∩ (A.biUnion (fun z => {z.1, z.2})) = I₁ ∪ I₂ := by
    ext x
    simp only [I₁, I₂, A₁, A₂, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hxF, z, hzA, rfl | rfl⟩
      · exact Or.inl ⟨z, ⟨hzA, hxF⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hzA, hxF⟩, rfl⟩
    · rintro (⟨z, ⟨hzA, hz1⟩, rfl⟩ | ⟨z, ⟨hzA, hz2⟩, rfl⟩)
      · exact ⟨hz1, z, hzA, Or.inl rfl⟩
      · exact ⟨hz2, z, hzA, Or.inr rfl⟩
  rw [hrhs, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
