import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.EdgeWeights


open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I]


variable {E : Type} [DecidableEq E] {m n : ℕ}
open Finsupp (single)


def scale (t : I → ZMod p) :=
  MvPolynomial.bind₁ (fun i => X i * C (t i))

lemma scaleCoeff (t : I → ZMod p) (h : ∀ i, t i ≠ 0) (P : MvPolynomial I (ZMod p)) :
    (scale t P).coeff (allExp I (p-1)) = P.coeff (allExp I (p-1)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q ih ik => simp [ih, ik]
  | monomial d a =>
    have he : scale t (monomial d a) = monomial d (a * ∏ i ∈ d.support, t i ^ d i) := by
      rw [scale, bind₁_monomial, monomial_eq, map_mul, map_prod, Finsupp.prod]
      simp only [mul_pow, Finset.prod_mul_distrib, map_pow]
      ring
    rw [he, coeff_monomial, coeff_monomial]
    by_cases hd : d = allExp I (p-1)
    · have ha : ∀ i, t i ^ (p-1) = 1 := fun i => (fieldPower _).trans (ite_eq_right (h i))
      simp [hd, ha]
    · simp [hd]

omit [Fintype I] in
lemma scaleK (t : I → ZMod p) (i j : I) (k : ℕ) :
    scale t (eK k (X i * C (t j)) (X j * C (t i))) =
      C ((t i * t j)^k) * eK k (X i) (X j) := by
  rw [eK, map_sum, eK, Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ≤ k ∧ k-d < p
  · rw [ite_eq_left h, ite_eq_left h]
    have hpw : C ((t i * t j)^k) =
        ((C (t i) * C (t j))^(k-d) * (C (t i) * C (t j))^d :
        MvPolynomial I (ZMod p)) := by rw [← pow_add, Nat.sub_add_cancel h.1, map_pow, map_mul]
    rw [hpw]
    simp only [scale, map_mul, map_pow, map_neg, bind₁_C_right, bind₁_X_right, ← neg_mul, mul_pow]
    ring
  · simp [h]

omit [Fintype I] in
lemma highZero (a b : MvPolynomial I (ZMod p)) (h : a = 0 ∨ b = 0) :
    eK (p+1) a b = 0 := by
  refine sum_eq_zero fun d hd => ?_
  have hd' := mem_range.mp hd
  split_ifs with e
  · have ht : p+1-d ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    rcases h with rfl|rfl <;> simp [zero_pow, ht, hd0]
  · rfl

variable [LinearOrder I]

def twinPair (b : Fin m × Fin 2 ≃ I) (u : Fin m) : I × I := (b (u,0), b (u,1))
def pairs (b : Fin m × Fin 2 ≃ I) := univ.image (twinPair b)
def need (p : ℕ) (b : Fin m × Fin 2 ≃ I) (q : I × I) :=
  if q ∈ pairs b then p+1 else 1

omit [Fintype I] [LinearOrder I] in
lemma pairInj (b : Fin m × Fin 2 ≃ I) : Function.Injective (twinPair b) := by
  intro i j h
  have e : b (i,0) = b (j,0) := congrArg Prod.fst h
  exact congrArg Prod.fst (b.injective e)

lemma subUpper (b : Fin m × Fin 2 ≃ I) (h : ∀ u, b (u,0) < b (u,1)) :
    pairs b ⊆ upper I := by
  intro q hq
  obtain ⟨u,_,rfl⟩ := mem_image.mp hq
  exact (memUpper _).mpr (h u)


lemma upperWeight (t : I → ZMod p) :
    (∏ q ∈ upper I, t q.1 * t q.2) = ∏ i, t i ^ (Fintype.card I - 1) := by
  let f : I → I → ZMod p := fun i j => if j ≠ i then t i else 1
  rw [← show (∏ i, ∏ j, f i j) = ∏ i, t i ^ (Fintype.card I - 1) by
    refine prod_congr rfl fun i _ => ?_
    unfold f
    rw [← Finset.prod_filter, show (univ.filter fun j => j ≠ i) = univ.erase i by ext; simp, Finset.prod_const,
      card_erase_of_mem (mem_univ _), card_univ]]
  rw [prodUpper f (fun i => by simp [f])]
  refine prod_congr rfl fun q hq => ?_
  have h := (memUpper _).mp hq
  simp [f,h.ne,h.ne']

omit [LinearOrder I] in
lemma twinWeight {R : Type} [CommMonoid R] (b : Fin m × Fin 2 ≃ I) (t : I → R) :
    (∏ u, t (b (u,0)) * t (b (u,1))) = ∏ i, t i := by
  simpa only [Fintype.prod_prod_type, Fin.prod_univ_two] using Equiv.prod_comp b t

lemma prodNeed (b : Fin m × Fin 2 ≃ I) (h : ∀ u, b (u,0) < b (u,1))
    (hc : Fintype.card I = p-1) (t : I → ZMod p) (ht : ∀ i, t i ≠ 0) :
    (∏ q ∈ upper I, (t q.1 * t q.2)^(need p b q)) = 1 := by
  classical
  have he (q : I × I) :
      (t q.1 * t q.2)^(need p b q) =
      (t q.1 * t q.2) * if q ∈ pairs b then t q.1 * t q.2 else 1 := by
    unfold need
    split_ifs
    · rw [pow_succ, ZMod.pow_card]
    · simp
  simp_rw [he]
  rw [prod_mul_distrib, upperWeight, ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (subUpper b h)]
  rw [pairs, prod_image (pairInj b).injOn]
  change _ * (∏ u, t (b (u,0)) * t (b (u,1))) = _
  rw [twinWeight, ← prod_mul_distrib]
  refine prod_eq_one ?_
  intro i _
  have hp := (Fact.out : p.Prime).two_le
  rw [← pow_succ, show Fintype.card I - 1 + 1 = p-1 by omega, fieldPower, ite_eq_right (ht i)]


def atOne (p : ℕ) [Fact p.Prime] (k : I × I → ℕ) : MvPolynomial I (ZMod p) :=
  ∏ q ∈ upper I, eK (k q) (X q.1) (X q.2)

lemma scaledProduct (b : Fin m × Fin 2 ≃ I) (h : ∀ u, b (u,0) < b (u,1))
    (hc : Fintype.card I = p-1) (t : I → ZMod p) :
    (eProd (need p b) t).coeff (allExp I (p-1)) =
      (∏ i, t i ^ (p-1)) * (atOne p (need p b)).coeff (allExp I (p-1)) := by
  by_cases ht : ∀ i, t i ≠ 0
  · have ho : ∀ i, t i ^ (p-1) = 1 := fun i => (fieldPower _).trans (ite_eq_right (ht i))
    rw [← scaleCoeff t ht]
    unfold eProd
    rw [map_prod]
    simp_rw [scaleK]
    rw [prod_mul_distrib, ← map_prod, prodNeed b h hc t ht, map_one, one_mul]
    simp [ho, atOne]
  · push Not at ht
    obtain ⟨i,hi⟩ := ht
    have hp := (Fact.out : p.Prime).two_le
    have hz : (∏ i, t i^(p-1)) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hi, zero_pow (by omega)])
    obtain ⟨⟨u,j⟩,rfl⟩ := b.surjective i
    have hm : twinPair b u ∈ pairs b := mem_image_of_mem _ (mem_univ _)
    have he : eProd (need p b) t = 0 := by
      apply prod_eq_zero (subUpper b h hm)
      rw [need, ite_eq_left hm]
      apply highZero
      fin_cases j
      · exact Or.inr (by simpa [twinPair] using hi)
      · exact Or.inl (by simpa [twinPair] using hi)
    rw [hz, he,zero_mul]
    rfl

lemma skewCoeff (l : I × I → E) (hl : Set.InjOn l (upper I))
    (μ : E →₀ ℕ) (hs : μ.support ⊆ (upper I).image l)
    (b : Fin m × Fin 2 ≃ I) (h : ∀ u, b (u,0) < b (u,1))
    (hc : Fintype.card I = p-1)
    (hk : ∀ q ∈ upper I, μ (l q) = need p b q) :
    ((skew (fun q => X (l q) : I × I → MvPolynomial E (ZMod p))).det ^ (p-1)).coeff μ =
      (atOne p (need p b)).coeff (allExp I (p-1)) := by
  rw [skewTarget l hl μ hs (need p b) hk p]
  simp_rw [scaledProduct b h hc]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : I) (c : ZMod p) => c ^ (p-1))]
  have he : Even (Fintype.card I) := by
    rw [← Fintype.card_congr b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨m, by omega⟩
  simp [fieldSum, he.neg_one_pow]

end
end Glynn19
