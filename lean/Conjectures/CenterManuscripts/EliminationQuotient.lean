import Mathlib

theorem Conjectures.CenterManuscripts.EliminationQuotient : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p q : A, Irreducible p → (¬ p ∣ q) → Module.Finite ℚ (A ⧸ Ideal.span ({p,q} : Set A))) := by
  classical
  intro A p q hp hq
  let I := Ideal.span ({p} : Set A)
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hq' : Ideal.Quotient.mk I q ≠ 0 :=
    fun e => hq (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have hpdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  have hqdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hq')
  have deq := ringKrullDim_eq_of_ringEquiv
    (R := (A ⧸ I) ⧸ (Ideal.span ({q} : Set A)).map (Ideal.Quotient.mk I))
    (S := A ⧸ (I ⊔ Ideal.span ({q} : Set A)))
    (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span ({q} : Set A)))
  rw [Ideal.map_span, Set.image_singleton] at deq
  rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_iff, Nat.cast_zero,
    Ideal.span_insert]
  change ringKrullDim (A ⧸ (I ⊔ Ideal.span ({q} : Set A))) ≤ 0
  rw [← deq]
  apply (WithBot.add_le_add_iff_right' (c := 1) (by simp) (by exact fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
  apply (WithBot.add_le_add_iff_right' (c := 1) (by simp) (by exact fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
  refine (add_le_add hqdim (le_refl 1)).trans (hpdim.trans ?_)
  have h0 : ringKrullDim ℚ = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  unfold A
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, h0]
  norm_num [Nat.card_eq_fintype_card]
  exact le_rfl
