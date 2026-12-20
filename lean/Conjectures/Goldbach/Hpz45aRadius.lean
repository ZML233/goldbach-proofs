import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz45aRadius : (by
  classical
  exact
    ∀ (I K : Finset ℕ) (F : ℕ → ℕ → ℚ) (D e : ℕ → ℚ) (E : ℚ),
      0 ≤ E → (∀ k ∈ K, 0 ≤ e k) →
      ((∃ g : (ℕ → ℚ) → ℚ, ∀ i ∈ I, ∀ y : ℕ → ℚ,
        (∀ k ∈ K, |y k - F i k| ≤ e k) → |g y - D i| ≤ E) ↔
       (∀ i ∈ I, ∀ j ∈ I, (∀ k ∈ K, |F i k - F j k| ≤ 2 * e k) →
          |D i - D j| ≤ 2 * E))) := by
  classical
  intro I K F D e E he _
  constructor
  · rintro ⟨g,hg⟩ i hi j hj h
    let y := fun k => (F i k + F j k) / 2
    have a := hg i hi y (by
      intro k hk
      have t := abs_le.mp (h k hk)
      unfold y
      rw [abs_le]
      constructor <;> linarith)
    have b := hg j hj y (by
      intro k hk
      have t := abs_le.mp (h k hk)
      unfold y
      rw [abs_le]
      constructor <;> linarith)
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  · intro h
    have aux (y : ℕ → ℚ) : ∃ d : ℚ, ∀ i ∈ I, (∀ k ∈ K, |y k - F i k| ≤ e k) → |d - D i| ≤ E := by
      let S := I.filter (fun i => ∀ k ∈ K, |y k - F i k| ≤ e k)
      by_cases hs : S.Nonempty
      · obtain ⟨j,hj,hm⟩ := S.exists_max_image D hs
        obtain ⟨hj,tj⟩ := Finset.mem_filter.mp hj
        refine ⟨D j - E, fun i hi ti => ?_⟩
        have a := hm i (Finset.mem_filter.mpr ⟨hi,ti⟩)
        have b := abs_le.mp (h i hi j hj (by
          intro k hk
          have u := abs_le.mp (ti k hk)
          have v := abs_le.mp (tj k hk)
          rw [abs_le]
          constructor <;> linarith))
        rw [abs_le]
        constructor <;> linarith
      · exact ⟨0, fun i hi ti => False.elim (hs ⟨i,Finset.mem_filter.mpr ⟨hi,ti⟩⟩)⟩
    choose g hg using aux
    exact ⟨g, fun i hi y => hg y i hi⟩
