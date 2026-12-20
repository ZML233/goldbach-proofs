import Conjectures.Erdos.P114.M4346
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Conjectures.Erdos.P114.M0083
import Conjectures.Erdos.P114.M0082
import Mathlib.Data.Nat.Choose.Sum
import Conjectures.Erdos.P114.M0456
section
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem real_log_one_sub_remainder (s:ℝ) (hs:0≤s) (hs1:s<1) :
    -Real.log (1-s)-s≤s^2/(2*(1-s)) := by
  have hn : ‖(s:ℂ)‖=s := by simp [Real.norm_eq_abs,abs_of_nonneg hs]
  have hh := Complex.norm_log_one_sub_inv_sub_self_le (z := (s:ℂ)) (by rwa [hn])
  have hp : 0<1-s := by linarith
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,
    ← Complex.ofReal_log (inv_nonneg.mpr hp.le),← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Real.log_inv,hn] at hh
  have he : s^2*(1-s)⁻¹/2=s^2/(2*(1-s)) := by field_simp
  rw [he] at hh
  exact (le_abs_self _).trans hh
theorem beta_log_generating_bound (N p s:ℝ) (hN:0≤N) (hp:0≤p) (hp1:p≤1)
    (hs:0≤s) (hs1:s<1) :
    N*Real.log (1-p*s)-N*p*Real.log (1-s)≤N*p*s^2/(2*(1-s)) := by
  have hps : p*s<1 := (mul_le_mul_of_nonneg_right hp1 hs).trans_lt (by simpa using hs1)
  have hlog := Real.log_le_sub_one_of_pos (show 0<1-p*s by linarith)
  have hrem := real_log_one_sub_remainder s hs hs1
  have h1 := mul_le_mul_of_nonneg_left hlog hN
  have h2 := mul_le_mul_of_nonneg_left hrem (mul_nonneg hN hp)
  calc
    _≤N*(1-p*s-1)-N*p*Real.log (1-s) := sub_le_sub_right h1 _
    _=N*p*(-Real.log (1-s)-s) := by ring
    _≤N*p*(s^2/(2*(1-s))) := h2
    _=_ := by ring
theorem inverse_beta_scalar_bound (m q:ℕ) (hm:223≤m) (hq:223*(q+1)≤33*m) :
    let s:ℝ := (46/5)/(m:ℝ)
    let p:ℝ := ((q:ℝ)+1)/((m:ℝ)+q+1)
    (1-p*s)^(m+q+1)/(1-s)^(q+1)-1<(1/25:ℝ) := by
  let s:ℝ := (46/5)/(m:ℝ)
  let p:ℝ := ((q:ℝ)+1)/((m:ℝ)+q+1)
  have hmR : (223:ℝ)≤m := by exact_mod_cast hm
  have hmpos : (0:ℝ)<m := by linarith
  have hqR : (223:ℝ)*((q:ℝ)+1)≤33*(m:ℝ) := by exact_mod_cast hq
  have hNp : ((m:ℝ)+q+1)*p=(q:ℝ)+1 := by dsimp only [p]; field_simp
  have hp : 0≤p := by dsimp only [p]; positivity
  have hp1 : p≤1 := by dsimp only [p]; apply (div_le_one (by positivity)).mpr; linarith
  have hs : 0≤s := by dsimp only [s]; positivity
  have hs1 : s<1 := by dsimp only [s]; apply (div_lt_one hmpos).mpr; linarith
  have hps : p*s<1 := (mul_le_mul_of_nonneg_right hp1 hs).trans_lt (by simpa using hs1)
  have hbase : 0<1-p*s := by linarith
  have hbase' : 0<1-s := by linarith
  have hbound := beta_log_generating_bound ((m:ℝ)+q+1) p s (by positivity) hp hp1 hs hs1
  rw [hNp] at hbound
  have he : ((q:ℝ)+1)*s^2/(2*(1-s))=
      ((q:ℝ)+1)*(46/5:ℝ)^2/(2*(m:ℝ)*((m:ℝ)-46/5)) := by
    dsimp only [s]
    field_simp
  rw [he] at hbound
  have hden : 0<2*(m:ℝ)*((m:ℝ)-46/5) := mul_pos (by positivity) (by linarith)
  have hsmall : ((q:ℝ)+1)*(46/5:ℝ)^2/(2*(m:ℝ)*((m:ℝ)-46/5))<(1/32:ℝ) := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_nonneg (show 0≤(m:ℝ)-223 by linarith) hmpos.le]
  let B:ℝ := (1-p*s)^(m+q+1)/(1-s)^(q+1)
  have hB : 0<B := div_pos (pow_pos hbase _) (pow_pos hbase' _)
  have hlog : Real.log B<(1/32:ℝ) := by
    dsimp only [B]
    rw [Real.log_div (pow_ne_zero _ hbase.ne') (pow_ne_zero _ hbase'.ne'),Real.log_pow,Real.log_pow]
    push_cast
    exact hbound.trans_lt hsmall
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hB] at hexp
  have herr := Real.exp_bound_div_one_sub_of_interval' (x := (1/32:ℝ)) (by norm_num) (by norm_num)
  change B-1<(1/25:ℝ)
  norm_num at herr
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal
namespace EHP
def centeredBetaProduct (m q:ℕ) (w:Fin m→ℂ) : ℂ :=
  (∫ x in (0:ℝ)..1, (1-(x:ℂ))^q*
    ∏ i, ((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ)
def centeredBetaGeneratingSum (m q:ℕ) (s:ℝ) : ℝ :=
  ∑ j∈range (m+1), (m.choose j:ℝ)*s^j*centeredBetaMoment m q j
theorem centeredBetaProduct_expansion (m q:ℕ) (w:Fin m→ℂ) :
    centeredBetaProduct m q w=
      ∑ j∈range (m+1),elementaryCoeff univ w j*(-1:ℂ)^j*(centeredBetaMoment m q j:ℂ) := by
  have hcoef : (m:ℂ)/(m+q+1)=((m:ℝ)/(m+q+1):ℝ) := by push_cast; rfl
  have he (x:ℝ) (hx:0<x) : (1-(x:ℂ))^q*
      (∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))=
      ∑ j∈range (m+1),elementaryCoeff univ w j*(-1:ℂ)^j*(centeredBetaKernel m q j x:ℂ) := by
    have hxC : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    have hp := elementary_homogeneous_expansion (univ:Finset (Fin m)) w (x:ℂ)
      (-((m:ℂ)/(m+q+1)-x)) hxC
    simp only [card_univ,Fintype.card_fin,mul_neg,← sub_eq_add_neg] at hp
    rw [hp,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [centeredBetaKernel,ofReal_mul,ofReal_pow,ofReal_sub,ofReal_one,ofReal_div,
      ofReal_add,ofReal_natCast]
    rw [neg_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ => elementaryCoeff univ w j*(-1:ℂ)^j*
      (centeredBetaKernel m q j x:ℂ)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (centeredBetaKernel_continuous m q j))).intervalIntegrable 0 1
  unfold centeredBetaProduct
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun x hx => he x hx.1),
    intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  simp only [centeredBetaMoment,ofReal_div]
  ring
theorem centeredBetaGeneratingSum_tail (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingSum m q s-1=
      ∑ j∈range m,(m.choose (j+1):ℝ)*s^(j+1)*centeredBetaMoment m q (j+1) := by
  unfold centeredBetaGeneratingSum
  rw [Finset.sum_range_succ']
  simp [centeredBetaMoment_zero]
theorem centeredBetaProduct_error_bound (m q:ℕ) (hm:0<m) (w:Fin m→ℂ)
    (W:ℝ) (hW:∑ i,‖w i‖≤W) :
    ‖centeredBetaProduct m q w-1‖≤centeredBetaGeneratingSum m q (W/(m:ℝ))-1 := by
  have he : centeredBetaProduct m q w-1=
      ∑ j∈range m,elementaryCoeff univ w (j+1)*(-1:ℂ)^(j+1)*(centeredBetaMoment m q (j+1):ℂ) := by
    rw [centeredBetaProduct_expansion,Finset.sum_range_succ']
    simp [elementaryCoeff_zero,centeredBetaMoment_zero]
  rw [he,centeredBetaGeneratingSum_tail]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j+1≤m := Nat.succ_le_of_lt (mem_range.mp hj)
  have hM := centeredBetaMoment_nonneg m q (j+1) hj'
  have hc := elementaryCoeff_norm_mean_bound hm w (j+1) hj' W hW
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hc hM
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Filter Finset
open scoped Topology ENNReal
namespace EHP
def centeredBetaGeneratingIntegral (m q:ℕ) (s:ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*((m:ℝ)/(m+q+1)))^m)/natBetaIntegral m q
theorem centeredBetaGeneratingSum_eq_integral (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingSum m q s=centeredBetaGeneratingIntegral m q s := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have he (x:ℝ) : (1-x)^q*((1-s)*x+s*a)^m=
      ∑ j∈range (m+1),(m.choose j:ℝ)*s^j*centeredBetaKernel m q j x := by
    have hbase : (1-s)*x+s*a=s*(a-x)+x := by ring
    rw [hbase,add_pow,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [centeredBetaKernel,mul_pow]
    dsimp only [a]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ => (m.choose j:ℝ)*s^j*centeredBetaKernel m q j x)
      volume 0 1 := ((centeredBetaKernel_continuous _ _ _).intervalIntegrable 0 1).const_mul _
  unfold centeredBetaGeneratingIntegral
  change _=(∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*a)^m)/_
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  unfold centeredBetaGeneratingSum
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  unfold centeredBetaMoment
  ring
theorem centeredBetaGeneratingIntegral_raw (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingIntegral m q s=
      ∑ j∈range (m+1),((m+q+1).choose j:ℝ)*
        (s*((m:ℝ)/(m+q+1)))^j*(1-s)^(m-j) := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have he (x:ℝ) : (1-x)^q*((1-s)*x+s*a)^m=
      ∑ j∈range (m+1),(m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q) := by
    rw [add_comm ((1-s)*x),add_pow,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ =>
      (m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q)) volume 0 1 :=
    (by fun_prop : Continuous (fun x:ℝ =>
      (m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q))).intervalIntegrable 0 1
  unfold centeredBetaGeneratingIntegral
  change (∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*a)^m)/_=_
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤m := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (m.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hj').ne'
  rw [intervalIntegral.integral_const_mul]
  change ((m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*natBetaIntegral (m-j) q)/_=_
  rw [mul_div_assoc,natBetaIntegral_raw_moment m q j hj']
  dsimp only [a]
  field_simp
theorem centeredBetaGeneratingSum_bound (m q:ℕ) (s:ℝ) (hs:0≤s) (hs1:s<1) :
    centeredBetaGeneratingSum m q s≤
      (1-(((q:ℝ)+1)/((m:ℝ)+q+1))*s)^(m+q+1)/(1-s)^(q+1) := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have ha : 0≤a := by dsimp only [a]; positivity
  have hb : 0<1-s := by linarith
  rw [centeredBetaGeneratingSum_eq_integral,centeredBetaGeneratingIntegral_raw]
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  rw [Finset.sum_mul]
  calc
    _=∑ j∈range (m+1),((m+q+1).choose j:ℝ)*(s*a)^j*(1-s)^(m+q+1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hnj : m-j+(q+1)=m+q+1-j := by have := mem_range.mp hj; omega
      dsimp only [a]
      rw [mul_assoc _ ((1-s)^(m-j)),← pow_add,hnj]
    _≤∑ j∈range (m+q+1+1),((m+q+1).choose j:ℝ)*(s*a)^j*(1-s)^(m+q+1-j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      positivity
    _=((s*a)+(1-s))^(m+q+1) := by rw [add_pow]; apply Finset.sum_congr rfl; intros; ring
    _=_ := by
      congr 1
      dsimp only [a]
      field_simp
      ring
theorem centeredBetaProduct_small_error (m q:ℕ) (hm:223≤m) (hq:223*(q+1)≤33*m)
    (w:Fin m→ℂ) (hw:∑ i,‖w i‖≤(46/5:ℝ)) :
    ‖centeredBetaProduct m q w-1‖<(1/25:ℝ) := by
  have hmR : (223:ℝ)≤m := by exact_mod_cast hm
  have hs : (46/5:ℝ)/(m:ℝ)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1 := centeredBetaProduct_error_bound m q (by omega) w (46/5) hw
  have h2 := centeredBetaGeneratingSum_bound m q ((46/5)/(m:ℝ)) (by positivity) hs
  exact (h1.trans (sub_le_sub_right h2 1)).trans_lt (inverse_beta_scalar_bound m q hm hq)
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal
namespace EHP
def natBetaDensity (m q:ℕ) (x:ℝ) : ℝ := x^m*(1-x)^q/natBetaIntegral m q
def inverseBetaCenteredIntegrand (m q:ℕ) (w:Fin m→ℂ) (x:ℝ) : ℂ :=
  (natBetaDensity m q x:ℂ)*
    ∏ i,(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1))
theorem natBetaDensity_nonneg (m q:ℕ) (x:ℝ) (hx:x∈Icc (0:ℝ) 1) :
    0≤natBetaDensity m q x := by
  unfold natBetaDensity
  exact div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (natBetaIntegral_pos _ _).le
theorem natBetaDensity_integral (m q:ℕ) :
    (∫ x in (0:ℝ)..1,natBetaDensity m q x)=1 := by
  unfold natBetaDensity
  rw [intervalIntegral.integral_div]
  exact div_self (natBetaIntegral_pos m q).ne'
theorem inverseBetaCenteredIntegrand_eq (m q:ℕ) (w:Fin m→ℂ) (x:ℝ) (hx:x≠0) :
    inverseBetaCenteredIntegrand m q w x=
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ) := by
  have hxC : (x:ℂ)≠0 := by exact_mod_cast hx
  have hN : (m:ℂ)+q+1≠0 := by
    have hr : (m:ℝ)+q+1≠0 := by positivity
    exact_mod_cast hr
  have hprod : (x:ℂ)^m*(∏ i,(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1)))=
      ∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)) := by
    calc
      _=∏ i:Fin m,(x:ℂ)*(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1)) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      _=_ := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
  unfold inverseBetaCenteredIntegrand natBetaDensity
  push_cast
  rw [← hprod]
  ring
theorem inverseBetaCenteredIntegrand_integrable (m q:ℕ) (w:Fin m→ℂ) :
    IntervalIntegrable (inverseBetaCenteredIntegrand m q w) volume 0 1 := by
  have hc : Continuous (fun x:ℝ =>
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ)) := by fun_prop
  apply (hc.intervalIntegrable 0 1).congr_uIoo
  intro x hx
  have hx' : x∈Ioo (0:ℝ) 1 := by simpa only [uIoo_of_le zero_le_one] using hx
  exact (inverseBetaCenteredIntegrand_eq m q w x hx'.1.ne').symm
theorem inverseBetaCenteredIntegrand_integral (m q:ℕ) (w:Fin m→ℂ) :
    (∫ x in (0:ℝ)..1,inverseBetaCenteredIntegrand m q w x)=centeredBetaProduct m q w := by
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (fun x hx => inverseBetaCenteredIntegrand_eq m q w x hx.1.ne'),intervalIntegral.integral_div]
  rfl
theorem inverse_beta_product_bound (n k:ℕ) (hn:256≤n) (hk:2≤k)
    (hkn:256*k≤33*n) (w:Fin (n-k)→ℂ) (hw:∑ i,‖w i‖≤(46/5:ℝ)) :
    IntervalIntegrable (inverseBetaCenteredIntegrand (n-k) (k-2) w) volume 0 1 ∧
    ‖(∫ x in (0:ℝ)..1,inverseBetaCenteredIntegrand (n-k) (k-2) w x)-1‖<(1/25:ℝ) := by
  refine ⟨inverseBetaCenteredIntegrand_integrable _ _ w,?_⟩
  rw [inverseBetaCenteredIntegrand_integral]
  exact centeredBetaProduct_small_error (n-k) (k-2) (by omega) (by omega) w hw
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal
namespace EHP
def betaRootIntegral (m q:ℕ) (ξ:Fin m→ℂ) (z:ℂ) : ℂ :=
  (∫ x in (0:ℝ)..1, (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i))/(natBetaIntegral m q:ℂ)
theorem betaRootIntegral_expansion (m q:ℕ) (ξ:Fin m→ℂ) (z:ℂ) (hz:z≠0) :
    betaRootIntegral m q ξ z=
      ∑ j∈range (m+1),(-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*
        (((m+q+1).choose j:ℂ)/(m.choose j:ℂ)) := by
  have he (x:ℝ) (hx:0<x) : (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i)=
      ∑ j∈range (m+1),(-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*
        ((x^(m-j)*(1-x)^q:ℝ):ℂ) := by
    have hxC:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
    have hh:=elementary_homogeneous_expansion (univ:Finset (Fin m)) ξ (z*x) (-1)
      (mul_ne_zero hz hxC)
    simp only [card_univ,Fintype.card_fin,mul_neg_one,← sub_eq_add_neg] at hh
    rw [hh,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [mul_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ =>
      (-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*((x^(m-j)*(1-x)^q:ℝ):ℂ)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  unfold betaRootIntegral
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun x hx => he x hx.1),
    intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤m:=Nat.le_of_lt_succ (mem_range.mp hj)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  change _*(natBetaIntegral (m-j) q:ℂ)/(natBetaIntegral m q:ℂ)=_
  rw [mul_div_assoc]
  have hmom:=congrArg (fun x:ℝ => (x:ℂ)) (natBetaIntegral_raw_moment m q j hj')
  push_cast at hmom
  rw [hmom]
theorem betaRootIntegral_centered (m q:ℕ) (hm:0<m) (ξ:Fin m→ℂ) (z:ℂ)
    (hz:∀ i,z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i≠0) :
    betaRootIntegral m q ξ z=
      (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        centeredBetaProduct m q (fun i =>
          (((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)) := by
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hN:(m:ℂ)+q+1≠0:=by
    have hr:(m:ℝ)+q+1≠0:=by positivity
    exact_mod_cast hr
  have he (x:ℝ) : (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i)=
      (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-
        ((((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        ((m:ℂ)/(m+q+1)-x))) := by
    have hp : (∏ i,(z*(x:ℂ)-ξ i))=
        (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        ∏ i,((x:ℂ)-((((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/
          (z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*((m:ℂ)/(m+q+1)-x)) := by
      rw [← prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hab : (((m+q+1:ℕ):ℂ)/(m:ℂ))*((m:ℂ)/(m+q+1))=1 := by
        push_cast
        field_simp
      have hzi:=hz i
      rw [mul_sub,← mul_assoc, mul_div_cancel₀ _ hzi]
      linear_combination (ξ i)*hab
    rw [hp]
    ring
  unfold betaRootIntegral centeredBetaProduct
  rw [intervalIntegral.integral_congr (fun x _ => he x),intervalIntegral.integral_const_mul]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex
namespace EHP
theorem polynomialHighPart_derivative_beta (F:ℂ[X]) (hF:F.Monic)
    (k:ℕ) (hk:2≤k) (hkn:k≤F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (z:ℂ) (hz:z≠0) :
    (polynomialHighPart F k).derivative.eval z=
      (F.natDegree:ℂ)*z^(k-1)*
        betaRootIntegral (monicIteratedDerivative F k).natDegree (k-2) ξ z := by
  let G:=monicIteratedDerivative F k
  have hG:=monicIteratedDerivative_monic F hF k hkn
  have hdeg:G.natDegree=F.natDegree-k:=monicIteratedDerivative_natDegree F hF k hkn
  have hN:G.natDegree+(k-2)+1=F.natDegree-1:=by omega
  rw [polynomialHighPart_reconstruction F k hkn,derivative_sum,eval_finsetSum,
    betaRootIntegral_expansion _ _ ξ z hz,mul_sum]
  simp only [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
  rw [show range (F.natDegree-k+1)=range (G.natDegree+1) by rw [hdeg]]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤G.natDegree:=Nat.le_of_lt_succ (mem_range.mp hj)
  have hchoose:(G.natDegree.choose j:ℂ)≠0:=by exact_mod_cast (Nat.choose_pos hj').ne'
  have hbin:((F.natDegree-1).choose j:ℂ)*(F.natDegree:ℂ)=
      (F.natDegree.choose j:ℂ)*((F.natDegree-j:ℕ):ℂ) := by
    have hh:=Nat.choose_mul_succ_eq (F.natDegree-1) j
    rw [Nat.sub_add_cancel (by omega:1≤F.natDegree)] at hh
    exact_mod_cast hh
  change ((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
    G.coeff (F.natDegree-k-j)*((F.natDegree-j:ℕ):ℂ)*z^(F.natDegree-j-1)=_
  rw [show F.natDegree-k-j=G.natDegree-j by rw [hdeg],
    show (F.natDegree-k).choose j=G.natDegree.choose j by rw [hdeg],
    monic_root_elementary_coeff G hG ξ hξ j hj',
    show F.natDegree-j-1=(k-1)+(G.natDegree-j) by omega,pow_add]
  change _=(F.natDegree:ℂ)*z^(k-1)*
    ((-1:ℂ)^j*elementaryCoeff univ ξ j*z^(G.natDegree-j)*
      (((G.natDegree+(k-2)+1).choose j:ℂ)/(G.natDegree.choose j:ℂ)))
  rw [hN]
  field_simp
  linear_combination -(elementaryCoeff univ ξ j)*hbin
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex
namespace EHP
theorem exp_neg_ratio_le_one_sub (t:ℝ) (_ht:0≤t) (ht1:t<1) :
    Real.exp (-t/(1-t))≤1-t := by
  have hpos:0<1-t:=sub_pos.mpr ht1
  have hlog:=Real.one_sub_inv_le_log_of_pos hpos
  have he:1-(1-t)⁻¹=-t/(1-t):=by field_simp; ring
  rw [he] at hlog
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog
theorem separated_root_factor_bounds (a R r:ℝ) (ha:0≤a) (hr:0<r) (hsep:a*R<r)
    (ξ z:ℂ) (hξ:‖ξ‖≤R) (hz:r≤‖z‖) :
    z-(a:ℂ)*ξ≠0 ∧
    ‖(a:ℂ)*ξ/(z-(a:ℂ)*ξ)‖≤a*‖ξ‖/(r-a*R) ∧
    ‖z‖*Real.exp (-(a*‖ξ‖/(r-a*R)))≤‖z-(a:ℂ)*ξ‖ := by
  have hzpos:0<‖z‖:=hr.trans_le hz
  have hD:0<r-a*R:=sub_pos.mpr hsep
  have hax:a*‖ξ‖≤a*R:=mul_le_mul_of_nonneg_left hξ ha
  have hax0:0≤a*‖ξ‖:=mul_nonneg ha (norm_nonneg _)
  have hn:‖(a:ℂ)*ξ‖=a*‖ξ‖:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hlower:r-a*R≤‖z-(a:ℂ)*ξ‖:=by
    have hh:=norm_sub_norm_le z ((a:ℂ)*ξ)
    rw [hn] at hh
    linarith
  have hnonzero:z-(a:ℂ)*ξ≠0:=norm_pos_iff.mp (hD.trans_le hlower)
  refine ⟨hnonzero,?_,?_⟩
  · rw [norm_div,hn]
    exact div_le_div_of_nonneg_left hax0 hD hlower
  · have hpoint:0<‖z‖-a*‖ξ‖:=by linarith
    have ht:a*‖ξ‖/‖z‖<1:=(div_lt_one hzpos).mpr (by linarith)
    have hexp:=exp_neg_ratio_le_one_sub (a*‖ξ‖/‖z‖) (div_nonneg hax0 hzpos.le) ht
    have he:(-(a*‖ξ‖/‖z‖))/(1-a*‖ξ‖/‖z‖)=-(a*‖ξ‖/(‖z‖-a*‖ξ‖)):=by field_simp
    rw [he] at hexp
    have hratio:a*‖ξ‖/(‖z‖-a*‖ξ‖)≤a*‖ξ‖/(r-a*R):=
      div_le_div_of_nonneg_left hax0 hD (by linarith)
    calc
      _≤‖z‖*Real.exp (-(a*‖ξ‖/(‖z‖-a*‖ξ‖))) := by
        gcongr
      _≤‖z‖*(1-a*‖ξ‖/‖z‖):=mul_le_mul_of_nonneg_left hexp hzpos.le
      _=‖z‖-a*‖ξ‖:=by field_simp
      _≤‖z-(a:ℂ)*ξ‖:=by simpa only [hn] using norm_sub_norm_le z ((a:ℂ)*ξ)
theorem separated_root_product_bounds (m:ℕ) (ξ:Fin m→ℂ)
    (a R r S:ℝ) (ha:0≤a) (hr:0<r) (hsep:a*R<r)
    (hξ:∀ i,‖ξ i‖≤R) (hS:∑ i,‖ξ i‖≤S) (z:ℂ) (hz:r≤‖z‖) :
    (∀ i,z-(a:ℂ)*ξ i≠0) ∧
    (∑ i,‖(a:ℂ)*ξ i/(z-(a:ℂ)*ξ i)‖)≤a*S/(r-a*R) ∧
    ‖z‖^m*Real.exp (-(a*S/(r-a*R)))≤‖∏ i,(z-(a:ℂ)*ξ i)‖ := by
  have hf:=fun i => separated_root_factor_bounds a R r ha hr hsep (ξ i) z (hξ i) hz
  have hD:0<r-a*R:=sub_pos.mpr hsep
  have hsum:a*(∑ i,‖ξ i‖)/(r-a*R)≤a*S/(r-a*R):=by gcongr
  refine ⟨fun i => (hf i).1,?_,?_⟩
  · calc
      _≤∑ i,a*‖ξ i‖/(r-a*R):=Finset.sum_le_sum fun i _ => (hf i).2.1
      _=a*(∑ i,‖ξ i‖)/(r-a*R):=by rw [← sum_div,← mul_sum]
      _≤_:=hsum
  · have hprod:(∏ i:Fin m,‖z‖*Real.exp (-(a*‖ξ i‖/(r-a*R))))≤
        ∏ i:Fin m,‖z-(a:ℂ)*ξ i‖ := by
      apply Finset.prod_le_prod₀
      · intros; positivity
      · intro i _; exact (hf i).2.2
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
      ← norm_prod] at hprod
    have he:(∑ i:Fin m,-(a*‖ξ i‖/(r-a*R)))=-(a*(∑ i,‖ξ i‖)/(r-a*R)):=by
      rw [sum_neg_distrib,← sum_div,← mul_sum]
    rw [he] at hprod
    apply le_trans _ hprod
    gcongr
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex
namespace EHP
theorem betaRootIntegral_lower_bound (m q:ℕ) (hm:223≤m)
    (hmq:223*(q+1)≤33*m) (ξ:Fin m→ℂ)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (24/25:ℝ)*‖z‖^m*Real.exp (-(46/5:ℝ))≤‖betaRootIntegral m q ξ z‖ := by
  let a:ℝ:=((m+q+1:ℕ):ℝ)/(m:ℝ)
  have hmpos:0<m:=by omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hmpos
  have ha:0≤a:=by dsimp [a]; positivity
  have hA:a≤(256/223:ℝ):=by
    dsimp [a]
    apply (div_le_iff₀ hmR).mpr
    have hmqR:(223:ℝ)*((q:ℝ)+1)≤33*(m:ℝ):=by exact_mod_cast hmq
    push_cast
    linarith
  have hsep:a*(577/1000:ℝ)<19/20:=by linarith
  have hD:0<(19/20:ℝ)-a*(577/1000):=by linarith
  have hW:a*(229/100:ℝ)/((19/20:ℝ)-a*(577/1000))<46/5:=by
    apply (div_lt_iff₀ hD).mpr
    linarith
  obtain ⟨hzero,hsum,hprod⟩:=separated_root_product_bounds m ξ a (577/1000) (19/20)
    (229/100) ha (by norm_num) hsep hR hS z hz
  let w:Fin m→ℂ:=fun i => ((a:ℂ)*ξ i)/(z-(a:ℂ)*ξ i)
  have hw:∑ i,‖w i‖≤(46/5:ℝ):=hsum.trans hW.le
  have herror:=centeredBetaProduct_small_error m q hm hmq w hw
  have hC:(24/25:ℝ)≤‖centeredBetaProduct m q w‖:=by
    have hh:=norm_sub_norm_le (1:ℂ) (centeredBetaProduct m q w)
    rw [norm_one,norm_sub_rev] at hh
    linarith
  have haC:(((m+q+1:ℕ):ℂ)/(m:ℂ))=(a:ℂ):=by dsimp [a]; push_cast; rfl
  have he:=betaRootIntegral_centered m q hmpos ξ z (by simpa only [haC] using hzero)
  simp only [haC] at he
  change betaRootIntegral m q ξ z=(∏ i,(z-(a:ℂ)*ξ i))*centeredBetaProduct m q w at he
  rw [he,norm_mul]
  have hlower:‖z‖^m*Real.exp (-(46/5:ℝ))≤‖∏ i,(z-(a:ℂ)*ξ i)‖:=by
    apply le_trans _ hprod
    gcongr
  calc
    _=(‖z‖^m*Real.exp (-(46/5:ℝ)))*(24/25:ℝ):=by ring
    _≤_:=mul_le_mul hlower hC (by norm_num) (norm_nonneg _)
theorem polynomialHighPart_derivative_lower_bound (F:ℂ[X]) (hF:F.Monic)
    (hn:256≤F.natDegree) (k:ℕ) (hk:2≤k) (hkn:256*k≤33*F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (24/25:ℝ)*(F.natDegree:ℝ)*‖z‖^(F.natDegree-1)*Real.exp (-(46/5:ℝ))≤
      ‖(polynomialHighPart F k).derivative.eval z‖ := by
  have hkn':k≤F.natDegree:=by omega
  have hdeg: (monicIteratedDerivative F k).natDegree=F.natDegree-k:=
    monicIteratedDerivative_natDegree F hF k hkn'
  have hm:223≤(monicIteratedDerivative F k).natDegree:=by rw [hdeg]; omega
  have hmq:223*((k-2)+1)≤33*(monicIteratedDerivative F k).natDegree:=by rw [hdeg]; omega
  have hzpos:0<‖z‖:=lt_of_lt_of_le (by norm_num) hz
  have h0:=betaRootIntegral_lower_bound _ (k-2) hm hmq ξ hR hS z hz
  rw [polynomialHighPart_derivative_beta F hF k hk hkn' ξ hξ z (norm_pos_iff.mp hzpos),
    norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hh:=mul_le_mul_of_nonneg_left h0
    (show 0≤(F.natDegree:ℝ)*‖z‖^(k-1) by positivity)
  refine le_trans ?_ hh
  rw [show F.natDegree-1=k-1+(monicIteratedDerivative F k).natDegree by omega,pow_add]
  ring_nf
  exact le_rfl
theorem polynomialHighPart_derivative_ne_zero_outside (F:ℂ[X]) (hF:F.Monic)
    (hn:256≤F.natDegree) (k:ℕ) (hk:2≤k) (hkn:256*k≤33*F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (polynomialHighPart F k).derivative.eval z≠0 := by
  have hlower:=polynomialHighPart_derivative_lower_bound F hF hn k hk hkn ξ hξ hR hS z hz
  have hzpos:0<‖z‖:=lt_of_lt_of_le (by norm_num) hz
  have hnpos:0<(F.natDegree:ℝ):=by exact_mod_cast (by omega:0<F.natDegree)
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlower)
end EHP
end
end
