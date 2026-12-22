import Mathlib

theorem Conjectures.Bsd.ClosureCrossLinearSubstitutionDegree : (by classical exact ∀ {R I J : Type*} [CommSemiring R] [Nontrivial R] [Fintype I] (L : (I → R) →ₗ[R] (J → R)) (f : MvPolynomial J R), ∃ g : MvPolynomial I R, g.totalDegree ≤ f.totalDegree ∧ ∀ x, MvPolynomial.eval x g = MvPolynomial.eval (L x) f) := by
  classical
  intro R I J _ _ _ L f
  let e : I → (I → R) := fun i => Pi.single i 1
  let w : J → MvPolynomial I R := fun j => ∑ i : I, MvPolynomial.X i * MvPolynomial.C (L (e i) j)
  have hw_deg : ∀ j : J, (w j).totalDegree ≤ 1 := by
    intro j
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    calc (MvPolynomial.X i * MvPolynomial.C (L (e i) j)).totalDegree
        ≤ (MvPolynomial.X i : MvPolynomial I R).totalDegree + (MvPolynomial.C (L (e i) j)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 0 := add_le_add (MvPolynomial.totalDegree_X i).le (by simp)
      _ = 1 := by ring
  have hw_eval : ∀ (x : I → R) (j : J), MvPolynomial.eval x (w j) = L x j := by
    intro x j
    have hx : x = ∑ i : I, x i • e i := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [w, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  let g : MvPolynomial I R := MvPolynomial.eval₂ MvPolynomial.C w f
  refine ⟨g, ?_, ?_⟩
  · dsimp only [g]
    rw [MvPolynomial.eval₂_eq]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
    calc (MvPolynomial.C (f.coeff s) * ∏ j ∈ s.support, (w j) ^ (s j)).totalDegree
        ≤ (MvPolynomial.C (f.coeff s) : MvPolynomial I R).totalDegree +
            (∏ j ∈ s.support, (w j) ^ (s j)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (∏ j ∈ s.support, (w j) ^ (s j)).totalDegree := by simp
      _ ≤ ∑ j ∈ s.support, ((w j) ^ (s j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s.support, s j * (w j).totalDegree :=
            Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ j ∈ s.support, s j * 1 :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hw_deg j)
      _ = s.sum (fun _ k => k) := by simp [Finsupp.sum]
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
  · intro x
    rw [show g = MvPolynomial.eval₂ MvPolynomial.C w f from rfl]
    rw [MvPolynomial.eval_eval₂]
    have h1 : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by
      ext r; simp
    have h2 : (fun j => MvPolynomial.eval x (w j)) = L x := funext (hw_eval x)
    rw [h1, h2]
    rfl
