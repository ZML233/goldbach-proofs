import Mathlib

theorem Conjectures.CenterManuscripts.FieldNormOneParameter : (by
  classical
  exact ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (a : L), σ (σ a) = a → σ a ≠ a → (∀ z : L, σ z = z → ∃ t : K, algebraMap K L t = z) → let f := fun t : Option K => match t with | none => (1:L) | some x => (algebraMap K L x-a)/(algebraMap K L x-σ a); Set.BijOn f Set.univ {u : L | u * σ u = 1}) := by
  intro K L _ _ _ σ a ha h fix f
  have da (x : K) : algebraMap K L x ≠ a := by
    intro e
    exact h (by rw [← e, σ.commutes])
  have db (x : K) : algebraMap K L x ≠ σ a := by
    intro e
    have t := congrArg σ e
    rw [σ.commutes, ha] at t
    exact da x t
  have iff1 (x : K) (u : L) :
      f (some x) = u ↔ (u-1) * algebraMap K L x = u * σ a - a := by
    change (_ / (algebraMap K L x - σ a) = u) ↔ _
    rw [div_eq_iff (sub_ne_zero.mpr (db x))]
    constructor <;> intro e <;> linear_combination -e
  have ne (x : K) : f (some x) ≠ 1 := by
    intro e
    have t := (iff1 x 1).mp e
    simp only [sub_self, zero_mul, one_mul] at t
    exact h (sub_eq_zero.mp t.symm)
  refine ⟨?_,?_,?_⟩
  · rintro (_|x) _
    · change (1:L)*σ 1 = 1
      simp
    · change f (some x)*σ (f (some x)) = 1
      dsimp [f]
      rw [map_div₀, map_sub, map_sub, σ.commutes, ha]
      field_simp [sub_ne_zero.mpr (db x), sub_ne_zero.mpr (da x)]
  · rintro (_|x) _ (_|y) _ e
    · rfl
    · exact (ne y e.symm).elim
    · exact (ne x e).elim
    · have t := (iff1 x _).mp e
      have z := (iff1 y _).mp rfl
      exact congrArg some ((algebraMap K L).injective
        (mul_left_cancel₀ (sub_ne_zero.mpr (ne y)) (t.trans z.symm)))
  · intro u hu
    change u*σ u = 1 at hu
    by_cases hu1 : u = 1
    · exact ⟨none,Set.mem_univ _,hu1.symm⟩
    have hz : σ u ≠ 1 := by intro e; apply hu1; simpa [e] using hu
    let z := (u * σ a - a) / (u-1)
    have t : σ z = z := by
      dsimp [z]
      rw [map_div₀, map_sub, map_mul, ha, map_sub, map_one]
      apply (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hu1)).mpr
      linear_combination (a - σ a) * hu
    obtain ⟨x,hx⟩ := fix z t
    refine ⟨some x,Set.mem_univ _,(iff1 x u).mpr ?_⟩
    rw [hx, mul_comm]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hu1)
