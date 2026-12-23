import Mathlib

theorem Conjectures.CenterManuscripts.FieldIntegralClosure : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (s : Finset K), Algebra.adjoin ℚ (↑s : Set K) = ⊤ → let A := Algebra.adjoin ℤ (↑s : Set K); let D := Algebra.adjoin ℤ ((↑s : Set K) ∪ {x : K | IsIntegral ℤ x}); ∀ x : K, (x ∈ D ↔ IsIntegral A x)) := by
  classical
  intro K _ _ s hs A D x
  have hAD : A ≤ D := by
    apply Algebra.adjoin_le
    intro z hz
    exact Algebra.subset_adjoin (Or.inl hz)
  constructor
  · intro hx
    have h : D ≤ (integralClosure A K).restrictScalars ℤ := by
      apply Algebra.adjoin_le
      intro y hy
      change IsIntegral A y
      rcases hy with hy | hy
      · have hya : y ∈ A := Algebra.subset_adjoin hy
        exact isIntegral_algebraMap (R := A) (A := K) (x := ⟨y,hya⟩)
      · exact IsIntegral.tower_top (show IsIntegral ℤ y from hy)
    exact h hx
  intro hx
  let O := NumberField.RingOfIntegers K
  have hO : ∀ o : O, algebraMap O K o ∈ D := fun o =>
    Algebra.subset_adjoin (Or.inr (NumberField.RingOfIntegers.isIntegral_coe o))
  let M := Algebra.adjoin A ({x} : Set K)
  have xm : x ∈ M := Algebra.subset_adjoin (Set.mem_singleton x)
  obtain ⟨t, ht⟩ := hx.fg_adjoin_singleton
  change Submodule.span A (↑t : Set K) = M.toSubmodule at ht
  let U := insert (1 : K) t
  let S := nonZeroDivisors O
  let J : FractionalIdeal S K :=
    ⟨Submodule.span O (↑U : Set K), FractionalIdeal.isFractional_of_fg (S := S) ⟨U, rfl⟩⟩
  have j1 : (1 : K) ∈ J := Submodule.subset_span
    (show (1 : K) ∈ (↑U : Set K) from Finset.mem_insert_self _ _)
  have j0 : J ≠ 0 := fun h => one_ne_zero (FractionalIdeal.eq_zero_iff.mp h _ j1)
  have e : J * J⁻¹ = 1 := mul_inv_cancel₀ j0
  have ee : (1 : K) ∈ J * J⁻¹ := by rw [e]; exact FractionalIdeal.one_mem_one S
  suffices x * (1 : K) ∈ D by simpa using this
  refine FractionalIdeal.mul_induction_on (C := fun z : K => x*z ∈ D) ee ?_ ?_
  · intro j hj k hk
    change j ∈ Submodule.span O (↑U : Set K) at hj
    refine Submodule.span_induction (p := fun y _ => x*(y*k) ∈ D) ?_ (by simp) ?_ ?_ hj
    · intro u hu
      have um : u ∈ M := by
        rcases Finset.mem_insert.mp (show u ∈ insert (1 : K) t from hu) with rfl|hu
        · exact M.one_mem
        · change u ∈ M.toSubmodule
          rw [← ht]
          exact Submodule.subset_span hu
      have hxu : x*u ∈ Submodule.span A (↑t : Set K) := by rw [ht]; exact M.mul_mem xm um
      rw [← mul_assoc]
      refine Submodule.span_induction (p := fun y _ => y*k ∈ D) ?_ (by simp) ?_ ?_ hxu
      · intro v hv
        have vj : v ∈ J := Submodule.subset_span (show v ∈ (↑U : Set K) from Finset.mem_insert_of_mem hv)
        have vk := FractionalIdeal.mul_mem_mul vj hk
        rw [e] at vk
        obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff S).mp vk
        exact ho ▸ hO o
      · intro a b _ _ ha hb; rw [add_mul]; exact D.add_mem ha hb
      · intro a b _ hb; rw [Algebra.smul_def, mul_assoc]; exact D.mul_mem (hAD a.property) hb
    · intro a b _ _ ha hb; rw [add_mul, mul_add]; exact D.add_mem ha hb
    · intro a b _ hb; rw [Algebra.smul_def, mul_assoc, mul_left_comm x]; exact D.mul_mem (hO a) hb
  · intro a b ha hb; rw [mul_add]; exact D.add_mem ha hb
