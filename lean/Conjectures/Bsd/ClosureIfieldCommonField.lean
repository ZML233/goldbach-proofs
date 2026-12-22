import Mathlib.NumberTheory.Cyclotomic.Basic

theorem Conjectures.Bsd.ClosureIfieldCommonField : (by classical exact ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K), (∃ x : K, x ^ 2 = -1) ∧ ∀ {F : Type} [Field F] [NumberField F], (∃ x : F, x ^ 2 = -1) → Nonempty (K →+* F)) := by
  let K := CyclotomicField 4 ℚ
  letI : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  refine ⟨K, inferInstance, inferInstance, IsCyclotomicExtension.isGalois {4} ℚ K, ?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
      (S := {4}) (n := 4) (Set.mem_singleton 4) (by decide)
    exact ⟨ζ, (IsPrimitiveRoot.pow (by decide : 0 < 4) hζ
      (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right⟩
  · intro F _ _ h
    obtain ⟨x, hx⟩ := h
    have hfour : x ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hx, neg_one_sq]
    have htwo : x ^ 2 ≠ 1 := by rw [hx]; norm_num
    have hp : IsPrimitiveRoot x 4 := by
      refine IsPrimitiveRoot.mk_of_lt x (by decide) hfour ?_
      intro l hl hlt he
      have hd := orderOf_dvd_of_pow_eq_one he
      have hd4 := orderOf_dvd_of_pow_eq_one hfour
      have d : orderOf x ∣ 2 := by
        have hh := Nat.dvd_gcd hd hd4
        rcases (show l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl
        · exact dvd_trans hh (by decide)
        · exact hd
        · exact dvd_trans hh (by decide)
      exact htwo (orderOf_dvd_iff_pow_eq_one.mp d)
    obtain ⟨e⟩ := IsCyclotomicExtension.nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot
      {4} ℚ K F (by
        intro n hn _
        rw [Set.mem_singleton_iff.mp hn]
        exact ⟨x,hp⟩)
    exact ⟨((IntermediateField.val _).comp e.toAlgHom).toRingHom⟩
