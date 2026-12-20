import Conjectures.Erdos.P114.M0010
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
section
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def natBetaIntegral (r s : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^r*(1-x)^s
theorem natBetaIntegral_eq_beta (r s : ℕ) :
    natBetaIntegral r s=realBetaIntegral ((r:ℝ)+1) ((s:ℝ)+1) := by
  simp only [natBetaIntegral,realBetaIntegral,add_sub_cancel_right,Real.rpow_natCast]
theorem natBetaIntegral_pos (r s : ℕ) : 0<natBetaIntegral r s := by
  rw [natBetaIntegral_eq_beta]
  exact realBetaIntegral_pos _ _ (by positivity) (by positivity)
theorem natBetaIntegral_eq_factorial (r s : ℕ) :
    natBetaIntegral r s=(r.factorial:ℝ)*s.factorial/(r+s+1).factorial := by
  rw [natBetaIntegral_eq_beta,realBetaIntegral_eq_gamma _ _ (by positivity) (by positivity),
    Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]
  have he : (r:ℝ)+1+((s:ℝ)+1)=((r+s+1:ℕ):ℝ)+1 := by push_cast; ring
  rw [he,Real.Gamma_nat_eq_factorial]
theorem natBetaIntegral_succ_left (r s : ℕ) :
    natBetaIntegral (r+1) s=((r:ℝ)+1)/((r:ℝ)+s+2)*natBetaIntegral r s := by
  simp only [natBetaIntegral_eq_beta,Nat.cast_add,Nat.cast_one]
  rw [realBetaIntegral_add_one_left ((r:ℝ)+1) ((s:ℝ)+1) (by positivity) (by positivity)]
  congr 2
  ring
theorem natBetaIntegral_raw_moment (m q j : ℕ) (hj : j≤m) :
    natBetaIntegral (m-j) q/natBetaIntegral m q=
      ((m+q+1).choose j:ℝ)/(m.choose j:ℝ) := by
  have hN : j≤m+q+1 := by omega
  rw [natBetaIntegral_eq_factorial,natBetaIntegral_eq_factorial,
    Nat.cast_choose ℝ hN,Nat.cast_choose ℝ hj]
  have he : m+q+1-j=m-j+q+1 := by omega
  rw [he]
  have hmf : (m.factorial:ℝ)≠0 := by positivity
  have hqf : (q.factorial:ℝ)≠0 := by positivity
  have hjf : (j.factorial:ℝ)≠0 := by positivity
  have hlf : ((m-j).factorial:ℝ)≠0 := by positivity
  have hnf : ((m+q+1).factorial:ℝ)≠0 := by positivity
  have hsf : ((m-j+q+1).factorial:ℝ)≠0 := by positivity
  field_simp
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def centeredBetaKernel (m q j : ℕ) (x : ℝ) : ℝ :=
  x^(m-j)*(1-x)^q*((m:ℝ)/(m+q+1)-x)^j
def centeredBetaMoment (m q j : ℕ) : ℝ :=
  (∫ x in (0:ℝ)..1, centeredBetaKernel m q j x)/natBetaIntegral m q
theorem centeredBetaKernel_continuous (m q j : ℕ) :
    Continuous (centeredBetaKernel m q j) := by
  unfold centeredBetaKernel
  fun_prop
theorem centeredBetaMoment_zero (m q : ℕ) : centeredBetaMoment m q 0=1 := by
  simp only [centeredBetaMoment,centeredBetaKernel,Nat.sub_zero,pow_zero,mul_one]
  exact div_self (natBetaIntegral_pos m q).ne'
theorem centeredBetaMoment_one (m q : ℕ) (hm : 0<m) : centeredBetaMoment m q 1=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hi : IntervalIntegrable (fun x:ℝ => x^r*(1-x)^q) volume 0 1 :=
    (by fun_prop : Continuous (fun x:ℝ => x^r*(1-x)^q)).intervalIntegrable 0 1
  have hj : IntervalIntegrable (fun x:ℝ => x^(r+1)*(1-x)^q) volume 0 1 :=
    (by fun_prop : Continuous (fun x:ℝ => x^(r+1)*(1-x)^q)).intervalIntegrable 0 1
  have he (x:ℝ) : centeredBetaKernel (r+1) q 1 x=
      (((r:ℝ)+1)/((r:ℝ)+q+2))*(x^r*(1-x)^q)-x^(r+1)*(1-x)^q := by
    simp only [centeredBetaKernel,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  unfold centeredBetaMoment
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hi.const_mul _) hj,
    intervalIntegral.integral_const_mul]
  change (((r:ℝ)+1)/((r:ℝ)+q+2)*natBetaIntegral r q-natBetaIntegral (r+1) q)/_=0
  rw [natBetaIntegral_succ_left]
  simp
theorem beta_stein_polynomial_integral (r q j : ℕ) (a : ℝ) :
    (∫ x in (0:ℝ)..1, x^r*(1-x)^q*(a-x)^j*
      (((r:ℝ)+1)*(1-x)*(a-x)-((q:ℝ)+1)*x*(a-x)-((j:ℝ)+1)*x*(1-x)))=0 := by
  let H (x:ℝ) := x^(r+1)*(1-x)^(q+1)*(a-x)^(j+1)
  let H' (x:ℝ) := x^r*(1-x)^q*(a-x)^j*
    (((r:ℝ)+1)*(1-x)*(a-x)-((q:ℝ)+1)*x*(a-x)-((j:ℝ)+1)*x*(1-x))
  have hd (x:ℝ) : HasDerivAt H (H' x) x := by
    have hh := (((hasDerivAt_id x).pow (r+1)).mul
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow (q+1))).mul
      (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow (j+1))
    convert hh using 1
    · rfl
    · simp only [H',Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,id_eq,
        Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
  have hc : Continuous H' := by dsimp only [H']; fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 1)
  simpa [H,H'] using hh
theorem centeredBetaMoment_recurrence (m q j : ℕ) (hj : j+2≤m) :
    ((m:ℝ)-j-1)*centeredBetaMoment m q (j+2)=
      ((j:ℝ)+1)*(((q:ℝ)+1)/((m:ℝ)+q+1)*centeredBetaMoment m q j+
        (1+((q:ℝ)+1)/((m:ℝ)+q+1))*centeredBetaMoment m q (j+1)) := by
  let a : ℝ := (m:ℝ)/(m+q+1)
  let p : ℝ := ((q:ℝ)+1)/(m+q+1)
  let r := m-j-2
  have hr0 : m-(j+2)=r := by dsimp only [r]; omega
  have hr1 : m-(j+1)=r+1 := by dsimp only [r]; omega
  have hr2 : m-j=r+2 := by dsimp only [r]; omega
  have hm : (m:ℝ)=(r:ℝ)+j+2 := by exact_mod_cast (by dsimp only [r]; omega : m=r+j+2)
  have hden : (m:ℝ)+q+1≠0 := by positivity
  let f (x:ℝ) := x^r*(1-x)^q*(a-x)^j*
    (((r:ℝ)+1)*(1-x)*(a-x)-((q:ℝ)+1)*x*(a-x)-((j:ℝ)+1)*x*(1-x))
  have he (x:ℝ) : a*f x=
      ((m:ℝ)-j-1)*centeredBetaKernel m q (j+2) x-
        ((j:ℝ)+1)*(p*centeredBetaKernel m q j x+
          (1+p)*centeredBetaKernel m q (j+1) x) := by
    simp only [f,centeredBetaKernel,hr0,hr1,hr2,pow_add,pow_one,pow_two]
    dsimp only [a,p]
    rw [hm]
    field_simp
    ring
  have hfj : IntervalIntegrable (centeredBetaKernel m q j) volume 0 1 :=
    (centeredBetaKernel_continuous _ _ _).intervalIntegrable 0 1
  have hfj1 : IntervalIntegrable (centeredBetaKernel m q (j+1)) volume 0 1 :=
    (centeredBetaKernel_continuous _ _ _).intervalIntegrable 0 1
  have hfj2 : IntervalIntegrable (centeredBetaKernel m q (j+2)) volume 0 1 :=
    (centeredBetaKernel_continuous _ _ _).intervalIntegrable 0 1
  have h := congrArg (fun g:ℝ→ℝ => ∫ x in (0:ℝ)..1, g x) (funext he)
  rw [intervalIntegral.integral_const_mul,beta_stein_polynomial_integral,
    intervalIntegral.integral_sub (hfj2.const_mul _) ((hfj.const_mul p).add (hfj1.const_mul (1+p)) |>.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hfj.const_mul p) (hfj1.const_mul (1+p)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  unfold centeredBetaMoment
  change _=((j:ℝ)+1)*(p*(_/_)+(1+p)*(_/_))
  have hb := (natBetaIntegral_pos m q).ne'
  field_simp
  nlinarith [h]
theorem centeredBetaMoment_nonneg (m q j : ℕ) (hj : j≤m) :
    0≤centeredBetaMoment m q j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [centeredBetaMoment_zero]; positivity
  | one => rw [centeredBetaMoment_one _ _ (by omega)]
  | more j h0 h1 =>
    have hrec := centeredBetaMoment_recurrence m q j hj
    have hjm : (0:ℝ)<(m:ℝ)-j-1 := by
      have hh : ((j+2:ℕ):ℝ)≤m := by exact_mod_cast hj
      push_cast at hh
      linarith
    have h0' := h0 (by omega)
    have h1' := h1 (by omega)
    have hnn : 0≤((j:ℝ)+1)*(((q:ℝ)+1)/((m:ℝ)+q+1)*centeredBetaMoment m q j+
        (1+((q:ℝ)+1)/((m:ℝ)+q+1))*centeredBetaMoment m q (j+1)) := by positivity
    nlinarith
end EHP
end
end
