import Conjectures.Erdos.P114.M0412
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
open Polynomial Complex Finset Set
namespace EHP
theorem realSlice_coeff_hasse (Q : ℂ[X]) (u : ℂ) (h : ℝ) (j : ℕ) :
    (realSlice Q u h).coeff j =
      ((hasseDeriv j (Q.comp (C u*X))).eval ((h:ℂ)*I)).im := by
  rw [←taylor_coeff,taylor_apply,comp_assoc,mul_comp,C_comp,X_comp]
  have he : (C u:ℂ[X])*(X+C ((h:ℂ)*I))=C u*X+C (u*(h:ℂ)*I) := by
    rw [mul_add,←C_mul,mul_assoc]
  rw [he]
  rfl
private def heightCoefficient (P : ℂ[X]) (j : ℕ) : ℝ[X] :=
  imaginaryPart ((hasseDeriv j P).comp (C I*X))
private theorem heightCoefficient_eval (P : ℂ[X]) (j : ℕ) (h : ℝ) :
    (heightCoefficient P j).eval h=((hasseDeriv j P).eval ((h:ℂ)*I)).im := by
  simp only [heightCoefficient,imaginaryPart_eval,eval_comp,eval_mul,eval_C,eval_X,mul_comm I]
private theorem heightCoefficient_deriv (P : ℂ[X]) (j : ℕ) (h : ℝ) :
    (heightCoefficient P j).derivative.eval h=(j+1:ℕ)*
      ((hasseDeriv (j+1) P).eval ((h:ℂ)*I)).re := by
  have hd := LinearMap.congr_fun (hasseDeriv_comp (R:=ℂ) 1 j) P
  change (hasseDeriv 1) ((hasseDeriv j) P)=((1+j).choose 1) • ((hasseDeriv (1+j)) P) at hd
  simp only [hasseDeriv_one,Nat.choose_one_right,Nat.add_comm 1 j,nsmul_eq_mul] at hd
  rw [heightCoefficient,imaginaryPart_derivative,imaginaryPart_eval,derivative_comp,hd]
  simp only [derivative_C_mul_X,eval_comp,eval_mul,eval_C,eval_X,eval_natCast,mul_comm I (h:ℂ),
    Complex.mul_im,Complex.mul_re,I_im,I_re,Complex.natCast_im,Complex.natCast_re,zero_mul,
    one_mul,zero_add,sub_zero,add_zero]
theorem exists_real_taylor_bound_between_heights (Q : ℂ[X]) (u : ℂ) (j : ℕ)
    (h₀ h₁ d K : ℝ) (hd : 0<d) (hsep : d≤h₁-h₀)
    (h0 : |(realSlice Q u h₀).coeff j|≤K) (h1 : |(realSlice Q u h₁).coeff j|≤K) :
    ∃ h∈Ioo h₀ h₁, |((hasseDeriv (j+1) (Q.comp (C u*X))).eval ((h:ℂ)*I)).re| ≤
      2*K/(d*(j+1:ℕ)) := by
  let P := Q.comp (C u*X)
  let f := heightCoefficient P j
  have hab : h₀<h₁ := by linarith only [hd,hsep]
  have hval (h : ℝ) : f.eval h=(realSlice Q u h).coeff j := by
    rw [realSlice_coeff_hasse]
    exact heightCoefficient_eval P j h
  obtain ⟨h,hh,hM⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => f.eval x)
    (fun x : ℝ => f.derivative.eval x) hab f.continuous.continuousOn
    (fun x _ => f.hasDerivAt x)
  rw [show f.derivative.eval h=_ from heightCoefficient_deriv P j h,hval,hval] at hM
  have hEq := congrArg abs hM
  have hj : (0:ℝ)<(j+1:ℕ) := by positivity
  rw [abs_mul,abs_of_pos hj,abs_div,abs_of_pos (sub_pos.mpr hab)] at hEq
  have hs : |(realSlice Q u h₁).coeff j-(realSlice Q u h₀).coeff j| ≤ 2*K := by
    linarith only [abs_sub ((realSlice Q u h₁).coeff j) ((realSlice Q u h₀).coeff j),h0,h1]
  refine ⟨_,hh,(le_div_iff₀ (mul_pos hd hj)).mpr ?_⟩
  have hb := (le_div_iff₀ (sub_pos.mpr hab)).mp hEq.le
  nlinarith only [hb,hs,mul_nonneg (sub_nonneg.mpr hsep) (mul_nonneg hj.le
    (abs_nonneg ((hasseDeriv (j+1) P).eval ((h:ℂ)*I)).re))]
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree<k) (hj : j<k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖≤H) (B : ℕ → ℝ)
    (hB : ∀ t, j<t → t<k → ‖P.coeff t‖≤B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖ ≤
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree < b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)
end EHP
