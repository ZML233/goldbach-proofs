import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Multiset

/- Choose one word in each support fiber, then extend the coefficient function by zero. This avoids multinomial factors over arbitrary commutative semirings. -/

theorem Conjectures.Bsd.ClosureWordsExistsWords : (by classical exact ∀ {ι : Type*} {R : Type*} [CommSemiring R] {n : ℕ} [Fintype ι] {f : MvPolynomial ι R} (P : R → Prop), P 0 → f.IsHomogeneous n → (∀ d : ι →₀ ℕ, P (f.coeff d)) → ∃ c : (Fin n → ι) → R, (∀ w : Fin n → ι, P (c w)) ∧ f = ∑ w : Fin n → ι, c w • ∏ i : Fin n, MvPolynomial.X (w i)) := by
  classical
  intro ι R _ n _ f P hzero hf hc
  have listWord (s : Multiset ι) :
      ∃ w : Fin s.card → ι, (∑ i, Finsupp.single (w i) 1 : ι →₀ ℕ) = s.toFinsupp := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.card_zero]
      exact ⟨Fin.elim0, by simp [Multiset.toFinsupp_zero]⟩
    | @cons a s ih =>
      obtain ⟨w, hw⟩ := ih
      rw [Multiset.card_cons]
      refine ⟨Fin.cons a w, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hw]
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
  let expn (w : Fin n → ι) := (∑ i, Finsupp.single (w i) 1 : ι →₀ ℕ)
  have existsWord (d : ↥f.support) : ∃ w : Fin n → ι, expn w = d.val := by
    have hdeg : d.val.degree = n := by
      by_contra h
      exact (MvPolynomial.mem_support_iff.mp d.property) (hf.coeff_eq_zero h)
    have hcard : d.val.toMultiset.card = n :=
      (Finsupp.card_toMultiset d.val).trans hdeg
    have h := listWord d.val.toMultiset
    rw [hcard, Multiset.toFinsupp_eq_iff.mpr (rfl : d.val.toMultiset = d.val.toMultiset)] at h
    exact h
  choose w hw using existsWord
  have hinj : Function.Injective w := by
    intro d d' h
    exact Subtype.ext ((hw d).symm.trans ((congrArg expn h).trans (hw d')))
  let c := Function.extend w (fun d => f.coeff d.val) (fun _ => 0)
  have cin (d : ↥f.support) : c (w d) = f.coeff d.val :=
    hinj.extend_apply _ _ _
  have cout (v : Fin n → ι) (hv : v ∉ Set.range w) : c v = 0 :=
    Function.extend_apply' _ _ _ hv
  refine ⟨c, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ Set.range w
    · obtain ⟨d, rfl⟩ := h
      rw [cin]
      exact hc _
    · rwa [cout v h]
  calc
    f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := MvPolynomial.as_sum f
    _ = ∑ d : ↥f.support, MvPolynomial.monomial d.val (f.coeff d.val) :=
      (Finset.sum_attach f.support (fun d => MvPolynomial.monomial d (f.coeff d))).symm
    _ = _ := by
      apply Fintype.sum_of_injective w hinj
      · intro v hv
        rw [cout v hv, zero_smul]
      · intro d
        rw [cin, ← MvPolynomial.C_mul', ← hw d]
        unfold expn
        rw [MvPolynomial.monomial_sum_index]
        rfl

