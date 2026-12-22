import Mathlib

theorem Conjectures.Bsd.ClosureWordsExistsWord : (by classical exact ∀ {ι : Type*} {n : ℕ} (R : Type*) [CommSemiring R] {d : ι →₀ ℕ}, Finsupp.degree d = n → ∃ w : Fin n → ι, MvPolynomial.monomial d (1 : R) = ∏ i, MvPolynomial.X (w i)) := by
  classical
  intro ι n R _ d hd
  let J := Σ i : d.support, Fin (d i.val)
  have hc : Fintype.card J = n := by
    rw [← hd]
    simp only [J, Fintype.card_sigma, Fintype.card_fin, Finset.sum_coe_sort]
    rfl
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1.val, ?_⟩
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  change _ = ∏ i, (fun j : J => MvPolynomial.X j.1.val : J → MvPolynomial ι R) (e i)
  refine Eq.trans ?_ (e.prod_comp (fun j : J => (MvPolynomial.X j.1.val : MvPolynomial ι R))).symm
  unfold J
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finset.prod_coe_sort d.support (fun i => (MvPolynomial.X i : MvPolynomial ι R) ^ d i)).symm
