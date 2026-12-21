module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

section

public section

noncomputable section

namespace DiameterSix
open Polynomial
open scoped BigOperators Polynomial

section Operator

variable {K : Type*} [Field K]


abbrev twoColourOperator (A D : K[X]) (lam delta : K) (Q : K[X]) : K[X] :=
  A * Q - C lam * D * Q.comp (X - C delta)


theorem twoColourOperator_injective {A D : K[X]} (hA : A.Monic) (hD : D.Monic)
    {lam : K} (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (twoColourOperator A D lam delta) := by
  intro P Q h
  have hz : A * (P - Q) - C lam * D * (P - Q).comp (X - C delta) = 0 := by
    rw [sub_comp, mul_sub, mul_sub, sub_sub_sub_comm]
    exact sub_eq_zero.mpr h
  have hc := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp hz)
  have hx : (X - C delta).natDegree ≠ 0 := by rw [natDegree_X_sub_C]; exact one_ne_zero
  simp only [leadingCoeff_mul, hA.leadingCoeff, hD.leadingCoeff, leadingCoeff_C,
    leadingCoeff_comp hx, leadingCoeff_X_sub_C, one_pow, one_mul, mul_one] at hc
  by_contra hpq
  have hn : (P - Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hpq)
  exact hlam (mul_right_cancel₀ hn (show lam * (P - Q).leadingCoeff =
    1 * (P - Q).leadingCoeff by simpa only [one_mul] using hc.symm))


abbrev wingPolynomial (w : Multiset K) : K[X] :=
  (w.map (fun a => X - C a)).prod


theorem twoColourWings_injective (knownLeft knownRight : Multiset K)
    {lam : K} (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun w : Multiset K =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight)
        lam delta (wingPolynomial w)) := by
  intro w w' h
  have hp := twoColourOperator_injective (monic_multisetProd_X_sub_C knownLeft)
    (monic_multisetProd_X_sub_C knownRight) hlam delta h
  simpa only [wingPolynomial, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

theorem wingPolynomial_add (s t : Multiset K) :
    wingPolynomial (s + t) = wingPolynomial s * wingPolynomial t := by simp [wingPolynomial]

theorem wingPolynomial_shift (s : Multiset K) (d : K) :
    (wingPolynomial s).comp (X - C d) = wingPolynomial (s.map (fun a => a + d)) := by
  have cons (b : K) (u : Multiset K) :
      wingPolynomial (b ::ₘ u) = (X - C b) * wingPolynomial u := by simp [wingPolynomial]
  induction s using Multiset.induction_on with
  | empty => simp [wingPolynomial]
  | cons a s ih =>
    simp only [Multiset.map_cons, cons, mul_comp, sub_comp, X_comp, C_comp, ih, map_add]
    congr 1
    abel

end Operator

end DiameterSix
end
end
end
