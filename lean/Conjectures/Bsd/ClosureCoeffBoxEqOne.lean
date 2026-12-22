import Mathlib

namespace ClosureCoeffBoxAux

open MvPolynomial

private lemma coeff_pow_mul_eq_zero {σ R : Type*} [CommRing R] {i : σ} {a : ℕ}
    (p : MvPolynomial σ R) (d : σ →₀ ℕ) (hd : d i < a) :
    (X i ^ a * p).coeff d = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split_ifs with h
  · exfalso
    have hi : a ≤ d i := by simpa using h i
    omega
  · rfl

private lemma adj_mul_expand {σ S : Type*} [Fintype σ] [DecidableEq σ] [CommRing S]
    (A : Matrix σ σ S) (v : σ → S) (i : σ) :
    v i * A.det = ∑ j : σ, (∑ k : σ, A j k * v k) * A.adjugate i j := by
  have h1 : (A.adjugate * A).mulVec v i = v i * A.det := by
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [← h1, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_comm]

end ClosureCoeffBoxAux

theorem Conjectures.Bsd.ClosureCoeffBoxEqOne : (by classical exact ∀ {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] {n : ℕ} (M : Matrix σ σ (MvPolynomial σ R)), (∀ i : σ, ∑ j : σ, M i j * MvPolynomial.X j = MvPolynomial.X i ^ (n + 1)) → M.det.coeff (Finsupp.equivFunOnFinite.symm (fun _ : σ => n)) = 1) := by
  classical
  intro σ R _ _ _ n M hM
  let box : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : σ => n)
  have hbox : ∀ i : σ, box i = n := fun i => rfl
  let D : Matrix σ σ (MvPolynomial σ R) := Matrix.diagonal (fun i => MvPolynomial.X i ^ n)
  have hD : ∀ i : σ, ∑ j : σ, D i j * MvPolynomial.X j = MvPolynomial.X i ^ (n + 1) := by
    intro i
    simp [D, Matrix.diagonal_apply, pow_succ]
  have hupdate : ∀ (A : Matrix σ σ (MvPolynomial σ R)) (i : σ) (v : σ → MvPolynomial σ R),
      (∀ j : σ, ∑ k : σ, A j k * MvPolynomial.X k = MvPolynomial.X j ^ (n + 1)) →
      (∑ k : σ, v k * MvPolynomial.X k = MvPolynomial.X i ^ (n + 1)) →
      (A.updateRow i v).det.coeff box = A.det.coeff box := by
    intro A i v hA hv
    let d : σ → MvPolynomial σ R := v - A i
    have hv_eq : v = A i + d := by simp [d]
    rw [hv_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, MvPolynomial.coeff_add]
    suffices hzero : (A.updateRow i d).det.coeff box = 0 by rw [hzero, add_zero]
    let B := A.updateRow i d
    have hB_exp := ClosureCoeffBoxAux.adj_mul_expand B (fun k => MvPolynomial.X k) i
    have hcoeff := congrArg (fun p : MvPolynomial σ R => p.coeff (box + Finsupp.single i 1)) hB_exp
    have hlhs : (MvPolynomial.X i * B.det).coeff (box + Finsupp.single i 1) = B.det.coeff box := by
      rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right, one_mul]
    rw [hlhs, MvPolynomial.coeff_sum] at hcoeff
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji : j = i
    · subst hji
      have hrow : ∑ k : σ, B j k * MvPolynomial.X k = 0 := by
        simp only [B, Matrix.updateRow_self, d, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
          hv, hA j, sub_self]
      rw [hrow, zero_mul]; simp
    · have hrow : ∑ k : σ, B j k * MvPolynomial.X k = MvPolynomial.X j ^ (n + 1) := by
        simp only [B, Matrix.updateRow_ne hji, hA j]
      rw [hrow]
      apply ClosureCoeffBoxAux.coeff_pow_mul_eq_zero
      simp [hbox j, Finsupp.single_eq_of_ne hji]
  have hstep : ∀ s : Finset σ,
      (Matrix.of fun i j => if i ∈ s then D i j else M i j).det.coeff box = M.det.coeff box := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine congrArg (fun M' : Matrix σ σ (MvPolynomial σ R) => M'.det.coeff box) (by ext i j; simp)
    | insert i t hit ih =>
      let A : Matrix σ σ (MvPolynomial σ R) := Matrix.of fun r c => if r ∈ t then D r c else M r c
      have hA : ∀ r : σ, ∑ c : σ, A r c * MvPolynomial.X c = MvPolynomial.X r ^ (n + 1) := by
        intro r
        by_cases hr : r ∈ t
        · simp [A, hr, hD r]
        · simp [A, hr, hM r]
      have hmat : (Matrix.of fun r c => if r ∈ insert i t then D r c else M r c) =
          A.updateRow i (D i) := by
        ext r c
        by_cases hr : r = i
        · subst hr; simp [Matrix.updateRow_self]
        · simp [A, Matrix.updateRow_ne hr, hr]
      rw [hmat, hupdate A i (D i) hA (hD i), ih]
  have huniv := hstep Finset.univ
  have hMeq : (Matrix.of fun i j => if i ∈ (Finset.univ : Finset σ) then D i j else M i j) = D := by
    ext i j; simp
  rw [hMeq] at huniv
  rw [← huniv, Matrix.det_diagonal]
  have hprod : (∏ i : σ, MvPolynomial.X i ^ n : MvPolynomial σ R) = MvPolynomial.monomial box 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hprod, MvPolynomial.coeff_monomial, if_pos rfl]
