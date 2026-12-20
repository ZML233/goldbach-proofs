import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Relation

theorem Conjectures.Goldbach.Hpz46sTight : (by
  classical
  exact
    ∀ (V : Finset ℕ) (d : ℕ → ℚ) (R : ℕ → ℕ → Prop),
      (∀ x y, R x y → x ∈ V ∧ y ∈ V) →
      ((∃ Z : Finset ℕ, Z ⊆ V ∧ (∀ i ∈ V \ Z, d i ≤ 0) ∧ (∀ i ∈ Z, 0 ≤ d i) ∧
        (∀ x y, R x y → y ∈ Z → x ∈ Z)) ↔
        (∀ x ∈ V, ∀ y ∈ V, d x < 0 → 0 < d y → ¬ Relation.ReflTransGen R x y))) := by
  classical
  intro V d R hR
  constructor
  · rintro ⟨Z, _, hneg, hpos, hclosed⟩ x hx y hy hdx hdy hpath
    have hyZ : y ∈ Z := by
      by_contra hn
      exact (not_le_of_gt hdy) (hneg y (Finset.mem_sdiff.mpr ⟨hy,hn⟩))
    have backwards {x y} (path : Relation.ReflTransGen R x y) : y ∈ Z → x ∈ Z := by
      induction path with
      | refl => exact id
      | tail _ edge ih => exact fun hz => ih (hclosed _ _ edge hz)
    have hxZ := backwards hpath hyZ
    exact (not_le_of_gt hdx) (hpos x hxZ)
  · intro h
    let Z := V.filter (fun x => ∃ y ∈ V, 0 < d y ∧ Relation.ReflTransGen R x y)
    refine ⟨Z, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨hiV, hiZ⟩ := Finset.mem_sdiff.mp hi
      apply le_of_not_gt
      intro hp
      exact hiZ (Finset.mem_filter.mpr ⟨hiV,i,hiV,hp,Relation.ReflTransGen.refl⟩)
    · intro i hi
      obtain ⟨hiV, y, hyV, hp, hpath⟩ := Finset.mem_filter.mp hi
      exact le_of_not_gt (fun hn => h i hiV y hyV hn hp hpath)
    · intro x y hxy hy
      obtain ⟨_, z, hz, hp, hpath⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(hR x y hxy).1,z,hz,hp,Relation.ReflTransGen.head hxy hpath⟩

