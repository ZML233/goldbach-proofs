import Conjectures.Erdos.P114.M0445
import Conjectures.Erdos.P114.M0420
import Mathlib.Data.Nat.Choose.Cast
noncomputable section
open Polynomial Complex Finset MeasureTheory Set
open scoped ENNReal
namespace EHP
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree ≤ p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree ≤ j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]
theorem iterated_realSlice_eq_hasse (p : ℂ[X]) (d : ℕ) (hd : d≤p.natDegree)
    (u : ℂ) (h : ℝ) :
    derivative^[d] (realSlice p u h) =
      C ((d.factorial:ℝ)*(p.natDegree.choose d:ℝ)) * realHasseSlice p d u h := by
  let A := p.comp (C u * X)
  let t : ℂ := (h:ℂ)*I
  have hchoose : (p.natDegree.choose d:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have hreal : realSlice p u h = imaginaryPart (A.comp (X+C t)) := by
    dsimp only [A,t,realSlice]
    rw [comp_assoc,mul_comp,C_comp,X_comp,mul_add,←C_mul]
    simp only [mul_assoc]
  have hlin := iterated_derivative_comp_linear A 1 t d
  simp only [one_pow,C_1,one_mul] at hlin
  have hfac : derivative^[d] A = C (d.factorial:ℂ) * hasseDeriv d A := by
    rw [←factorial_smul_hasseDeriv,nsmul_eq_mul]
    simp
  rw [hreal,imaginaryPart_iterated_derivative,hlin,hfac,mul_comp,C_comp,
    realHasseSlice,taylor_apply,←imaginaryPart_C_ofReal_mul,rotatedHasseSlice,mul_comp,C_comp]
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ←mul_assoc,←C_mul,mul_inv_cancel_right₀ hchoose]
theorem intersection_le_of_nonsplit_hasse (p : ℂ[X]) (d : ℕ) (hd : d+2≤p.natDegree)
    (θ h : ℝ) (hs : realSlice p (Complex.exp ((θ:ℂ)*I)) h ≠ 0)
    (hbad : ¬(realHasseSlice p d (Complex.exp ((θ:ℂ)*I)) h).Splits) :
    curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ (p.natDegree-2:ℕ) := by
  let u := Complex.exp ((θ:ℂ)*I)
  let S := realSlice p u h
  have hr : ¬ (derivative^[d] S).Splits := by
    intro hsplit
    rw [show S=realSlice p u h from rfl,iterated_realSlice_eq_hasse p d (by omega)] at hsplit
    have hpos : 0 < (d.factorial:ℝ)*(p.natDegree.choose d:ℝ) :=
      mul_pos (by exact_mod_cast Nat.factorial_pos d) (by exact_mod_cast Nat.choose_pos (by omega : d≤p.natDegree))
    apply hbad
    simpa only [←mul_assoc,←C_mul,inv_mul_cancel₀ hpos.ne',C_1,one_mul] using
      hsplit.C_mul (((d.factorial:ℝ)*(p.natDegree.choose d:ℝ))⁻¹)
  have nonreal := real_root_count_add_two_le_of_not_splits _ hr
  have rolle := real_root_count_le_iterated_derivative S d
  have deg := Polynomial.natDegree_iterate_derivative S d
  have base := realSlice_natDegree_le p u h
  change S.natDegree ≤ p.natDegree at base
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast (show S.roots.toFinset.card ≤ p.natDegree-2 by omega)
end EHP
