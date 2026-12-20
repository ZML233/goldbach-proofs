import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hps18vCutMask : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (D : ℕ → Finset ℕ) (E : ℕ → ℕ → Prop),
      (∀ i ∈ L, ∀ j ∈ R, i < j) →
      let ok := fun (S : Finset ℕ) (f : ℕ → ℕ) =>
        (∀ i ∈ S, f i ∈ D i) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → f i < f j ∧ ¬ E (f i) (f j)
      let bad := fun f : ℕ → ℕ => (R.biUnion D).filter (fun y =>
        ∃ i ∈ L, y ≤ f i ∨ E (f i) y)
      let join := fun (f g : ℕ → ℕ) (i : ℕ) => if i ∈ L then f i else g i
      let masks := (R.biUnion D).powerset.filter (fun B => ∃ f, ok L f ∧ bad f = B)
      (∀ f g, ok L f → ok R g →
        (ok (L ∪ R) (join f g) ↔ Disjoint (bad f) (R.image g))) ∧
      ∃ P : Finset (ℕ → ℕ), P.card ≤ masks.card ∧ (∀ f ∈ P, ok L f) ∧
        ∀ g, ok R g → (∃ f, ok L f ∧ ok (L ∪ R) (join f g)) →
          ∃ f ∈ P, ok (L ∪ R) (join f g)) := by
  classical
  intro L R D E sep ok bad join masks
  have right (f g : ℕ → ℕ) (j : ℕ) (hj : j ∈ R) : join f g j = g j := by
    have hn : j ∉ L := fun h => (Nat.lt_irrefl j) (sep j h j hj)
    simp [join, hn]
  have left (f g : ℕ → ℕ) (i : ℕ) (hi : i ∈ L) : join f g i = f i := by
    simp [join, hi]
  have aux : ∀ f g, ok L f → ok R g →
      (ok (L ∪ R) (join f g) ↔ Disjoint (bad f) (R.image g)) := by
    intro f g hf hg
    rw [Finset.disjoint_left]
    constructor
    · intro h y hy hy'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨i, hi, he⟩ := (Finset.mem_filter.mp hy).2
      have hh := h.2 i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) (sep i hi j hj)
      rw [left f g i hi, right f g j hj] at hh
      exact he.elim (not_le.mpr hh.1) hh.2
    · intro h
      constructor
      · intro i hi
        rcases Finset.mem_union.mp hi with hL | hR
        · rw [left f g i hL]
          exact hf.1 i hL
        · rw [right f g i hR]
          exact hg.1 i hR
      · intro i hi j hj he
        rcases Finset.mem_union.mp hi with il | ir <;>
          rcases Finset.mem_union.mp hj with jl | jr
        · rw [left f g i il, left f g j jl]
          exact hf.2 i il j jl he
        · rw [left f g i il, right f g j jr]
          have hn : ¬ (g j ≤ f i ∨ E (f i) (g j)) := fun a =>
            h (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, jr, hg.1 j jr⟩,
              i, il, a⟩) (Finset.mem_image_of_mem g jr)
          exact ⟨Nat.lt_of_not_ge (fun a => hn (.inl a)), fun a => hn (.inr a)⟩
        · exact False.elim ((not_lt_of_ge he.le) (sep j jl i ir))
        · rw [right f g i ir, right f g j jr]
          exact hg.2 i ir j jr he
  let pick := fun B : Finset ℕ => if h : ∃ f, ok L f ∧ bad f = B then
      Classical.choose h else fun _ => 0
  have pick_spec (B : Finset ℕ) (hB : B ∈ masks) : ok L (pick B) ∧ bad (pick B) = B := by
    have h := (Finset.mem_filter.mp hB).2
    dsimp only [pick]
    rw [dif_pos h]
    exact Classical.choose_spec h
  refine ⟨aux, masks.image pick, Finset.card_image_le, ?_, ?_⟩
  · intro f hf
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hf
    exact (pick_spec B hB).1
  · intro g hg h
    obtain ⟨f, hf, hfg⟩ := h
    have hm : bad f ∈ masks := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f, hf, rfl⟩
    have hh := pick_spec (bad f) hm
    refine ⟨pick (bad f), Finset.mem_image_of_mem pick hm, (aux _ _ hh.1 hg).mpr ?_⟩
    rw [hh.2]
    exact (aux f g hf hg).mp hfg
