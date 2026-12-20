import Conjectures.Erdos.P114.M0611
import Conjectures.Erdos.P114.M0095
noncomputable section
open Polynomial Finset
open EHP.Certificates
namespace EHP
theorem marked_root_coefficient_mean {k : ℕ} (hk : 0<k) (ξ : Fin (k+1) → ℂ)
    (i : Fin (k+1)) (A : ℝ) (_hA : 0<A)
    (hr : (∑ j, ‖ξ j‖) ≤ (1000/433)*A) (lo hi : ℚ)
    (hl : (lo:ℝ)*A ≤ ‖ξ i‖) (hh : ‖ξ i‖ ≤ (hi:ℝ)*A)
    (j : ℕ) (hj : j ≤ k+1) :
    ‖(labeledPolynomial ξ).coeff (k+1-j)‖ ≤ (markedMeanCap k lo hi j:ℝ)*A^j := by
  let η : Fin k → ℂ := fun t => ξ (i.succAbove t)
  let J := labeledPolynomial η
  have hfac : labeledPolynomial ξ = (X-C (ξ i))*J :=
    Fin.prod_univ_succAbove (fun t => X-C (ξ t)) i
  have hsum : (∑ t, ‖η t‖) ≤ (1000/433-(lo:ℝ))*A := by
    rw [Fin.sum_univ_succAbove (fun t => ‖ξ t‖) i] at hr
    dsimp only [η]
    linarith only [hr,hl]
  let u := (1000/433-(lo:ℝ))/(k:ℝ)
  have hmean : (∑ t, ‖η t‖)/(k:ℝ) ≤ u*A := by
    convert div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k : (0:ℝ)≤k) using 1; ring
  have hJ (s : ℕ) (hs : s≤k) :
      ‖J.coeff (k-s)‖ ≤ (k.choose s:ℝ)*(u*A)^s :=
    (labeled_coefficient_mean hk η s hs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmean _) (by positivity))
  cases j with
  | zero =>
    have hlead : (labeledPolynomial ξ).coeff (k+1) = 1 := by
      simpa only [labeledPolynomial_degree] using (labeledPolynomial_monic ξ).coeff_natDegree
    simp [hlead, markedMeanCap]
  | succ j =>
    have hjk : j≤k := by omega
    have hprod := mul_le_mul hh (hJ j hjk) (norm_nonneg _)
      ((norm_nonneg (ξ i)).trans hh)
    rw [hfac, sub_mul, coeff_sub, coeff_C_mul, Nat.add_sub_add_right]
    simp only [markedMeanCap, ←Nat.choose_eq_fast_choose, Rat.cast_add,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    change _ ≤ ((k.choose (j+1):ℝ)*u^(j+1)+(hi:ℝ)*k.choose j*u^j)*A^(j+1)
    by_cases hstep : j<k
    · have hd : k-j=(k-(j+1))+1 := by omega
      have hX : (X*J).coeff (k-j) = J.coeff (k-(j+1)) := by
        rw [hd,coeff_X_mul]
      rw [hX]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      apply (add_le_add (hJ (j+1) (by omega)) hprod).trans_eq
      rw [mul_pow,mul_pow,pow_succ A]
      ring
    · have heq : j=k := by omega
      subst j
      rw [Nat.sub_self,coeff_X_mul_zero,zero_sub,norm_neg,norm_mul]
      rw [Nat.sub_self] at hprod
      apply hprod.trans_eq
      rw [Nat.choose_eq_zero_of_lt (by omega : k<k+1),Nat.cast_zero,zero_mul,zero_add,mul_pow,pow_succ A]
      ring
end EHP
