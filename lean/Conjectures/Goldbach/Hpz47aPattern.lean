import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int

theorem Conjectures.Goldbach.Hpz47aPattern : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℤ) (k : ℕ),
      (∀ J : Finset ℕ, J ⊆ I → J.card ≤ k → (∑ t ∈ T.filter (fun t => ∀ j ∈ J, t ∈ A j), w t) = 0) →
      ∀ B : Finset ℕ, B ⊆ I → B.card ≤ k → ∀ U : Finset ℕ, U ⊆ B →
      (∑ t ∈ T.filter (fun t => B.filter (fun j => t ∈ A j) = U), w t) = 0) := by
  classical
  intro T I A w k h B hb hc U hu
  let S := fun (Y Z : Finset ℕ) => T.filter (fun t =>
    (∀ j ∈ Y, t ∈ A j) ∧ (∀ j ∈ Z, t ∉ A j))
  have aux (Z : Finset ℕ) (hz : Z ⊆ B) (Y : Finset ℕ) (hy : Y ⊆ B) :
      ∑ t ∈ S Y Z, w t = 0 := by
    induction Z using Finset.induction_on generalizing Y with
    | empty =>
      simpa [S] using h Y (hy.trans hb) ((Finset.card_le_card hy).trans hc)
    | @insert j Z hj ih =>
      obtain ⟨jb,zb⟩ := Finset.insert_subset_iff.mp hz
      have a := ih zb Y hy
      have b := ih zb (insert j Y) (Finset.insert_subset jb hy)
      have e : (S Y Z).filter (fun t => t ∈ A j) = S (insert j Y) Z := by
        ext t
        simp only [S,Finset.mem_filter,Finset.forall_mem_insert]
        grind
      have f : (S Y Z).filter (fun t => t ∉ A j) = S Y (insert j Z) := by
        ext t
        simp only [S,Finset.mem_filter,Finset.forall_mem_insert]
        grind
      rw [← Finset.sum_filter_add_sum_filter_not (S Y Z) (fun t => t ∈ A j) w,e,f,b,zero_add] at a
      exact a
  have e : T.filter (fun t => B.filter (fun j => t ∈ A j) = U) = S U (B \ U) := by
    ext t
    simp only [S,Finset.mem_filter,Finset.ext_iff,Finset.mem_sdiff]
    simp only [Finset.subset_iff] at hu
    grind
  rw [e]
  exact aux _ Finset.sdiff_subset _ hu
