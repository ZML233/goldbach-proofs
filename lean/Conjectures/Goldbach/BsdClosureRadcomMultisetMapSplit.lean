import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomMultisetMapSplit : (by classical exact ∀ {ι κ : Type*} {t : Multiset ι} {f : ι → κ} {u v : Multiset κ}, Multiset.map f t = u + v → ∃ a b : Multiset ι, t = a + b ∧ Multiset.map f a = u ∧ Multiset.map f b = v) := by
  intro ι κ t f u v h
  induction u using Multiset.induction_on generalizing t with
  | empty => exact ⟨0, t, by simp, by simp, by simpa using h⟩
  | cons x u ih =>
    have hx : x ∈ Multiset.map f t := by rw [h, Multiset.cons_add]; simp
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, hxy, Multiset.cons_add, Multiset.cons_inj_right] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := ih h
    exact ⟨Multiset.cons y a, b, (Multiset.cons_add _ _ _).symm, by rw [Multiset.map_cons, hxy, ha], hb⟩
