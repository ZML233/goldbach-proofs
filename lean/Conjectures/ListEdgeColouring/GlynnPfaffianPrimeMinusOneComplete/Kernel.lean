import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Scaling


open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type}


variable {m : ℕ}
open Finsupp (single)


lemma factRev {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) * (p-1-k).factorial = (-1 : ZMod p)^(k+1) := by
  induction k with
  | zero => simp [ZMod.wilsons_lemma]
  | succ k ih =>
    have he : p - 1 - k = p - 1 - (k+1) + 1 := by omega
    have hn : (↑(p - 1 - k) : ZMod p) = -((k : ZMod p)+1) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, ← Nat.cast_add,
        show p-1-k+(k+1) = p by omega]
      exact ZMod.natCast_self p
    specialize ih (by omega)
    rw [he, Nat.factorial_succ (p-1-(k+1)), Nat.cast_mul, ← he, hn] at ih
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    linear_combination -ih

def invStep (p k : ℕ) [Fact p.Prime] : ZMod p := ((k+1 : ℕ) : ZMod p)⁻¹

lemma facPair {k : ℕ} (hk : k+2 < p) :
    fac p (p-1-k) * fac p (k+2) * (-1 : ZMod p)^(k+2) =
      invStep p (k+1) - invStep p k := by
  have h := factRev (p:=p) (k:=k) (by omega)
  have ha : ((k+1 : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hb : ((k+2 : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)
  have hf := factNZ (p:=p) (n:=p-1-k) (by omega)
  have hg := factNZ (p:=p) (n:=k) (by omega)
  unfold fac invStep
  rw [Nat.factorial_succ (k+1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul,
    pow_succ, ← h]
  field_simp
  push_cast
  ring


lemma lowK (x y : MvPolynomial I (ZMod p)) : eK 1 x y = x-y := by
  have hp := (Fact.out : p.Prime).two_le
  rw [eK, ← sum_range_add_sum_Ico _ hp]
  rw [sum_eq_zero (s := Ico 2 p) (fun d hd => by
    have h : ¬ d ≤ 1 := by have := (mem_Ico.mp hd).1; omega
    simp [h]), add_zero]
  simp [sum_range_succ, fac, show 1 < p from hp, show 0 < p by omega, sub_eq_add_neg]

lemma highK (x y : MvPolynomial I (ZMod p)) :
    eK (p+1) x y =
      ∑ k ∈ range (p-2), C (invStep p (k+1) - invStep p k) * x^(p-1-k) * y^(k+2) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [eK, ← sum_range_add_sum_Ico _ hp]
  rw [sum_eq_zero (s := range 2) (fun d hd => by
    have h : ¬ p+1-d < p := by have := mem_range.mp hd; omega
    simp [h]), zero_add]
  symm
  refine sum_bij' (fun k _ => k+2) (fun d _ => d-2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Ico]; intros; omega
  · simp only [mem_range, mem_Ico]; intros; omega
  · intros; omega
  · simp only [mem_Ico]; intros; omega
  · intro k hk
    have hk' : k+2 < p := by have := mem_range.mp hk; omega
    rw [ite_eq_left (by omega : k+2 ≤ p+1 ∧ p+1-(k+2) < p),
      show p+1-(k+2) = p-1-k by omega, ← facPair hk', map_mul, map_pow,
      neg_pow, map_neg, map_one]
    ring

def wedge (p : ℕ) [Fact p.Prime] (x y : MvPolynomial I (ZMod p)) :=
  ∑ k ∈ range (p-1), C (invStep p k) * x^(p-1-k) * y^(k+1)


lemma boundaryK (x y : MvPolynomial I (ZMod p)) :
    (x-y) * wedge p x y = eK (p+1) x y +
      C (invStep p 0) * y * x^p - C (invStep p (p-2)) * x * y^p := by
  have hp := (Fact.out : p.Prime).two_le
  let A (k : ℕ) := C (invStep p k) * x^(p-1-k) * y^(k+1)
  have he : wedge p x y = ∑ k ∈ range (p-2+1), A k := by
    rw [show p-2+1 = p-1 by omega]
    rfl
  rw [he,sub_mul, Finset.mul_sum, Finset.mul_sum,
    sum_range_succ' (fun k => x * A k), sum_range_succ (fun k => y * A k)]
  have h₀ : x * A 0 = C (invStep p 0) * y * x^p := by
    unfold A
    rw [Nat.sub_zero, pow_one, show x^p = x^(p-1) * x by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  have h₁ : y * A (p-2) = C (invStep p (p-2)) * x * y^p := by
    unfold A
    rw [show p-1-(p-2)=1 by omega, pow_one, show y^p = y^(p-2+1) * y by
      rw [← pow_succ, show p-2+1+1=p by omega]]
    ring
  have ht : (∑ k ∈ range (p-2), x * A (k+1)) -
      (∑ k ∈ range (p-2), y * A k) = eK (p+1) x y := by
    rw [← sum_sub_distrib, highK]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have hx : x^(p-1-k) = x^(p-1-(k+1)) * x := by
      rw [← pow_succ, show p-1-(k+1)+1 = p-1-k by omega]
    unfold A
    rw [hx, map_sub, pow_succ y (k+1)]
    ring
  rw [h₀,h₁,← ht]
  ring

def SameTop (p : ℕ) [Fact p.Prime] [Fintype I] (a b : MvPolynomial I (ZMod p)) :=
  ∀ f : MvPolynomial I (ZMod p), (f*a).coeff (allExp I (p-1)) =
    (f*b).coeff (allExp I (p-1))

variable [Fintype I]

lemma vanishAt (f : MvPolynomial I (ZMod p)) (i : I) :
    (f * X i ^ p).coeff (allExp I (p-1)) = 0 := by
  classical
  have hn : ¬ single i p ≤ allExp I (p-1) := by
    intro h
    have he := h i
    simp only [Finsupp.single_eq_same, allExp_apply] at he
    have := (Fact.out : p.Prime).two_le
    omega
  rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right hn]

lemma matchTop (i j : I) :
    SameTop p (eK (p+1) (X i) (X j)) ((X i-X j) * wedge p (X i) (X j)) := by
  intro f
  rw [boundaryK, mul_sub, mul_add, ← mul_assoc f (_ * X j), ← mul_assoc f (_ * X i)]
  simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, vanishAt, add_zero, sub_zero]

lemma sameProd {J : Type} (s : Finset J) (a b : J → MvPolynomial I (ZMod p))
    (h : ∀ j ∈ s, SameTop p (a j) (b j)) : SameTop p (∏ j ∈ s, a j) (∏ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f; simp
  | @insert j s hj ih =>
    intro f
    have hs := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [prod_insert hj, prod_insert hj, ← mul_assoc, hs, mul_right_comm f (a j),
      h j (mem_insert_self _ _), mul_right_comm f _ (b j), mul_assoc]


variable [LinearOrder I]

def vand (p : ℕ) (I : Type) [Fintype I] [LinearOrder I] : MvPolynomial I (ZMod p) :=
  ∏ q ∈ upper I, (X q.1 - X q.2)

lemma atOneVand (b : Fin m × Fin 2 ≃ I) (h : ∀ u, b (u,0) < b (u,1)) :
    (atOne p (need p b)).coeff (allExp I (p-1)) =
    (vand p I * ∏ u, wedge p (X (b (u,0))) (X (b (u,1)))).coeff (allExp I (p-1)) := by
  let G (q : I × I) := (X q.1 - X q.2) *
    if q ∈ pairs b then wedge p (X q.1) (X q.2) else 1
  have hs : ∀ q ∈ upper I, SameTop p (eK (need p b q) (X q.1) (X q.2)) (G q) := by
    intro q _
    by_cases e : q ∈ pairs b
    · simpa only [G,need,ite_eq_left e] using (matchTop (p:=p) q.1 q.2)
    · intro f
      simp only [G,need,ite_eq_right e,lowK,mul_one]
  have ht := sameProd (upper I) _ _ hs 1
  rw [one_mul,one_mul] at ht
  unfold G at ht
  rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (subUpper b h),
      pairs, prod_image (pairInj b).injOn] at ht
  exact ht

end
end Glynn19
