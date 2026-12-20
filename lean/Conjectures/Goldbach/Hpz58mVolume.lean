import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz58mVolume : (by
  classical
  exact
    ∀ (I C : Finset ℕ) (w : ℕ → ℕ) (z : ℚ), C ⊆ I →
      let err := fun S : Finset ℕ => ∑ i ∈ ((S \ C) ∪ (C \ S)), w i
      (∑ S ∈ I.powerset, z ^ (err S)) = ∏ i ∈ I, (1 + z ^ (w i))) := by
  classical
  intro I C w z hCI
  dsimp only
  let φ : Finset ℕ → Finset ℕ := fun S => (S \ C) ∪ (C \ S)
  have hφ_invol : ∀ S, φ (φ S) = S := by
    intro S
    ext x
    simp only [φ, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hφ_sub : ∀ S, S ⊆ I → φ S ⊆ I := by
    intro S hSI x hx
    simp only [φ, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with ⟨hxS, _⟩ | ⟨hxC, _⟩
    · exact hSI hxS
    · exact hCI hxC
  have hbij :
      (∑ S ∈ I.powerset, z ^ (∑ i ∈ φ S, w i)) =
        ∑ T ∈ I.powerset, z ^ (∑ i ∈ T, w i) := by
    refine Finset.sum_bij (fun S _ => φ S) ?_ ?_ ?_ ?_
    · intro S hS
      exact Finset.mem_powerset.mpr (hφ_sub S (Finset.mem_powerset.mp hS))
    · intro S₁ _ S₂ _ h
      have := congrArg φ h
      rwa [hφ_invol, hφ_invol] at this
    · intro T hT
      refine ⟨φ T, Finset.mem_powerset.mpr (hφ_sub T (Finset.mem_powerset.mp hT)), hφ_invol T⟩
    · intro _ _
      rfl
  rw [hbij]
  have hprod : ∀ s : Finset ℕ,
      (∑ T ∈ s.powerset, z ^ (∑ i ∈ T, w i)) = ∏ i ∈ s, (1 + z ^ (w i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.powerset_insert, Finset.prod_insert ha]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
        intro U₁ hU₁ U₂ hU₂ heq
        have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
        have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have hx := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hxa] using hx
      rw [Finset.sum_union hdisj, Finset.sum_image hinj]
      have himg :
          (∑ U ∈ s.powerset, z ^ (∑ i ∈ insert a U, w i)) =
            z ^ (w a) * ∑ U ∈ s.powerset, z ^ (∑ i ∈ U, w i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [Finset.sum_insert haU, pow_add]
      rw [himg, ← ih]
      ring
  exact hprod I
