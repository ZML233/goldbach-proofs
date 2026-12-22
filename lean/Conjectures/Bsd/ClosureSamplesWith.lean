import Mathlib

theorem Conjectures.Bsd.ClosureSamplesWith : (by classical exact ∀ {α β : Type*} {s : Set α} {f : α → β}, (f '' s).Finite → ∀ {a : α}, a ∈ s → ∃ t : Finset α, a ∈ t ∧ (∀ ⦃a : α⦄, a ∈ t → a ∈ s) ∧ (∀ ⦃a : α⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧ (∀ ⦃a : α⦄, a ∈ t → ∀ ⦃b : α⦄, b ∈ t → f a = f b → a = b)) := by
  classical
  intro α β s f h a ha
  have hex (x : f '' s) : ∃ b ∈ s, f b = x.val ∧ (x.val = f a → b = a) := by
    by_cases e : x.val = f a
    · exact ⟨a,ha,e.symm,fun _ => rfl⟩
    obtain ⟨b,hb,eb⟩ := x.property
    exact ⟨b,hb,eb,fun he => (e he).elim⟩
  choose g hg eg ag using hex
  let t := Set.range g
  have ht : t.Finite := by
    letI := h.fintype
    exact Set.finite_range g
  refine ⟨ht.toFinset, ht.mem_toFinset.mpr ⟨⟨f a, a, ha, rfl⟩,ag ⟨f a, a, ha, rfl⟩ rfl⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := ht.mem_toFinset.mp hx
    exact hg i
  · intro x hx
    let i : f '' s := ⟨f x,x,hx,rfl⟩
    exact ⟨g i,ht.mem_toFinset.mpr ⟨i,rfl⟩,(eg i).symm⟩
  · intro x hx y hy e
    obtain ⟨i,rfl⟩ := ht.mem_toFinset.mp hx
    obtain ⟨j,rfl⟩ := ht.mem_toFinset.mp hy
    rw [eg,eg] at e
    exact congrArg g (Subtype.ext e)
