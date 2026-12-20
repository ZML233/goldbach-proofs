import Conjectures.Erdos.P114.M0072
import Mathlib.Tactic
noncomputable section
open Polynomial Complex Finset Metric Set
namespace EHP
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree≤d)
    (B : ℕ → ℝ) (hb : ∀ i<d, ‖P.coeff i‖≤B i) (r : ℝ) (hr : 0<r)
    (hdom : (∑ i∈range d, B i*r^i)<‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖<r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1≤t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖ ≤ B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)
theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hdeg : F.natDegree≤n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree≤n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n:ℂ)⁻¹ (X:ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0=0 := by
    simp only [P,coeff_sub,coeff_C_zero,sub_self,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero]
  have hpos (j : ℕ) : P.coeff (j+1)=(1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1) := by
    simp only [P,coeff_sub,coeff_C_succ,sub_zero,mul_assoc,coeff_C_mul,coeff_X_mul,
      coeff_derivative,Nat.cast_succ,div_eq_mul_inv]
    ring
  have hn₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n=a+1 at ha
    rw [ha,hpos,←ha,div_self hn₀,sub_self,zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p:=P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ,htop,zero_mul,add_zero,show n=n-1+1 by omega,sum_range_succ',h₀,zero_mul,add_zero] at he
  simp only [hpos] at he
  simpa only [P,eval_sub,eval_C,eval_mul,hz,mul_zero,sub_zero] using he
theorem critical_value_diameter_of_critical_radius (F : ℂ[X]) (n : ℕ) (hn : 1≤n)
    (hdeg : F.natDegree=n) (B : ℕ → ℝ)
    (hb : ∀ j, 0<j → j<n → ‖F.coeff j‖≤B j)
    (r : ℝ) (hr : 0<r)
    (hloc : ∀ z, IsCriticalPoint F z → ‖z‖<r)
    (hval : (∑ j∈range (n-1), (1-((j+1:ℕ):ℝ)/(n:ℝ))*B (j+1)*r^(j+1))<1) :
    diam (criticalValues F)<2 := by
  let Y : ℝ := ∑ j∈range (n-1), (1-((j+1:ℕ):ℝ)/(n:ℝ))*B (j+1)*r^(j+1)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hscalar (j : ℕ) (hj : j∈range (n-1)) : 0≤1-((j+1:ℕ):ℝ)/(n:ℝ) :=
    sub_nonneg.mpr ((div_le_one hnR).mpr (by exact_mod_cast (by have := mem_range.mp hj; omega : j+1≤n)))
  have hbound (w : ℂ) (hw : w∈criticalValues F) : ‖w-F.coeff 0‖≤Y := by
    obtain ⟨z,hz,rfl⟩ := hw
    rw [eval_sub_constant_at_critical_point F n hn hdeg.le z hz]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    have hnorm : ‖1-((j+1:ℕ):ℂ)/(n:ℂ)‖ = 1-((j+1:ℕ):ℝ)/(n:ℝ) := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_div,
        ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hscalar j hj)]
    simp only [norm_mul,norm_pow,hnorm]
    have hcoef := hb (j+1) (by omega) (by have := mem_range.mp hj; omega)
    have hNN := (norm_nonneg _).trans hcoef
    have hrz := (hloc z hz).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcoef (hscalar j hj))
      (pow_le_pow_left₀ (norm_nonneg _) hrz _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (hscalar j hj) hNN)
  have hY : 0≤Y := sum_nonneg (fun j hj => mul_nonneg
    (mul_nonneg (hscalar j hj) ((norm_nonneg _).trans (hb (j+1) (by omega) (by have := mem_range.mp hj; omega))))
    (pow_nonneg hr.le _))
  have hdiam : diam (criticalValues F)≤2*Y := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have ht := dist_triangle x (F.coeff 0) y
    rw [dist_comm (F.coeff 0) y] at ht
    simp only [dist_eq_norm] at ht ⊢
    linarith only [ht,hbound x hx,hbound y hy]
  exact hdiam.trans_lt (by dsimp [Y]; linarith only [hval])
theorem critical_value_diameter_of_coefficient_sums (F : ℂ[X]) (n : ℕ) (hn : 1≤n)
    (hF : F.Monic) (hdeg : F.natDegree=n) (B : ℕ → ℝ)
    (hb : ∀ j, 0<j → j<n → ‖F.coeff j‖≤B j)
    (r : ℝ) (hr : 0<r)
    (hdom : (∑ j∈range (n-1), (j+1:ℕ)*B (j+1)*r^j)<(n:ℝ)*r^(n-1))
    (hval : (∑ j∈range (n-1), (1-((j+1:ℕ):ℝ)/(n:ℝ))*B (j+1)*r^(j+1))<1) :
    diam (criticalValues F)<2 := by
  have hdf : F.derivative.natDegree≤n-1 := hdeg ▸ natDegree_derivative_le F
  have hdcoef (j : ℕ) (hj : j<n-1) : ‖F.derivative.coeff j‖ ≤ (j+1:ℕ)*B (j+1) := by
    rw [coeff_derivative,norm_mul,←Nat.cast_succ,Complex.norm_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_left (hb (j+1) (by omega) (by omega)) (by positivity)
  have hleading : ‖F.derivative.coeff (n-1)‖=(n:ℝ) := by
    have htop : F.coeff n=1 := by rw [←hdeg,F.coeff_natDegree,hF.leadingCoeff]
    have hi : n-1+1=n := by omega
    have he : ((n-1:ℕ):ℂ)+1=(n:ℂ) := by exact_mod_cast hi
    rw [coeff_derivative,hi,htop,he,one_mul,Complex.norm_natCast]
  have hloc (z : ℂ) (hz : IsCriticalPoint F z) : ‖z‖<r :=
    root_radius_of_coefficient_sum F.derivative (n-1) hdf _ hdcoef r hr
      (by rwa [hleading]) z hz
  exact critical_value_diameter_of_critical_radius F n hn hdeg B hb r hr hloc hval
end EHP
