import Mathlib

theorem Conjectures.Bsd.ClosureJetsRecordPiTaylor : (by
  classical
  exact
    ∀ {R : Type*} [CommRing R] {I : Type*} {ι : Type*} {σ : Type*} [Fintype σ] [Algebra ℂ R],
          (∀ (S : Subring (I → R)) (s : Finset ι) (f : I → ι → R),
            (∀ j ∈ s, (fun i => f i j) ∈ S) → (fun i => ∑ j ∈ s, f i j) ∈ S) ∧
          (∀ (S : Subring (I → R)) (s : Finset ι) (f : I → ι → R),
            (∀ j ∈ s, (fun i => f i j) ∈ S) → (fun i => ∏ j ∈ s, f i j) ∈ S) ∧
          (∀ (S : Subring (I → R)) (f : MvPolynomial σ ℂ),
            (∀ d, (fun _ : I => algebraMap ℂ R (f.coeff d)) ∈ S) →
            ∀ (x : I → σ → R), (∀ j, (fun i => x i j) ∈ S) →
              (fun i => MvPolynomial.aeval (x i) f) ∈ S) ∧
          (∀ (y d : σ → R) (f : MvPolynomial σ ℂ),
            (∀ i j, d i * d j = 0) →
            MvPolynomial.aeval (y + d) f = MvPolynomial.aeval y f + ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i f) * d i)) := by
  classical
  intro R _ I ι σ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S s f hf
    have h : (∑ j ∈ s, (fun i => f i j)) ∈ S := S.sum_mem hf
    simpa only [Finset.sum_fn] using h
  · intro S s f hf
    have h : (∏ j ∈ s, (fun i => f i j)) ∈ S := S.prod_mem hf
    simpa only [Finset.prod_fn] using h
  · intro S f hcoeff x hx
    have he : (fun i => MvPolynomial.aeval (x i) f) =
        ∑ m ∈ f.support,
          (fun _ : I => algebraMap ℂ R (f.coeff m)) *
            ∏ j : σ, (fun i => x i j) ^ m j := by
      funext i
      simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rw [he]
    apply S.sum_mem
    intro m _
    apply S.mul_mem (hcoeff m)
    apply S.prod_mem
    intro j _
    exact S.pow_mem (hx j) (m j)
  · intro y d f hnil
    let E : MvPolynomial σ ℂ →ₐ[ℂ] R := MvPolynomial.aeval y
    let D (p : MvPolynomial σ ℂ) : R := ∑ i, E (MvPolynomial.pderiv i p) * d i
    have hDadd (p q : MvPolynomial σ ℂ) : D (p + q) = D p + D q := by
      simp only [D, map_add, add_mul, Finset.sum_add_distrib]
    have hDmul (p q : MvPolynomial σ ℂ) : D (p * q) = D p * E q + E p * D q := by
      simp only [D, MvPolynomial.pderiv_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    have hDX (j : σ) : D (MvPolynomial.X j) = d j := by
      unfold D
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
      · simp
    have hEX (j : σ) : E (MvPolynomial.X j) = y j := by simp [E]
    have hzero (p : MvPolynomial σ ℂ) (j : σ) : D p * d j = 0 := by
      simp only [D, Finset.sum_mul, mul_assoc, hnil, mul_zero, Finset.sum_const_zero]
    change MvPolynomial.aeval (y + d) f = E f + D f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [E, D, MvPolynomial.pderiv_C]
    | add p q hp hq =>
      simp only [map_add, hp, hq, hDadd]
      ring
    | mul_X p j ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X, Pi.add_apply, hDmul, hEX, hDX]
      calc
        _ = E p * y j + (D p * y j + E p * d j) + D p * d j := by ring
        _ = _ := by rw [hzero, add_zero]
