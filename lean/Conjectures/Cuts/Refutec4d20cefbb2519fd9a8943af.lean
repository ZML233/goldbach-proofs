import Mathlib
import Conjectures.Goldbach.Mertens1874TotientSummatoryAsymptotic
import Conjectures.Goldbach.ZetaZeroCountExplicit

/-!
# An angular obstruction for the nonnegative Farey kernel (PV11)

The related problem of a polynomial with nonnegative coefficients vanishing
on this grid is discussed by Alper Ferudun, OEIS A402829, notes, §§6–7
(https://oeis.org/A402829/a402829_2.txt). The Mellin oscillation argument
below is motivated by that work. We use a different profile obtained by
integrating the logarithmic comparison on rotated rays.

After centering the trigonometric polynomial, each prescribed root occurs
at least twice. The radial log integral gives the triangular angular bound
in AngleLaw, with no error term from the unspecified roots. Scaling by H
and retaining only fixed numerators in the Farey grid forces a nonnegative
residual. Its Mellin transform has a nonreal pole at a zeta zero but no
positive real singularity, contradicting Landau's principle.
-/

noncomputable section
namespace PV
open Finset MeasureTheory
open scoped Classical Polynomial

def grid (H : ℕ) := (Finset.Icc 2 H).biUnion fun d =>
 ((Finset.Ico 1 d).image fun a : ℕ => (a:ℝ)/(d:ℝ))
def ok (H D : ℕ) : Prop :=
 ∃ w : ℕ → ℝ, (∀ k ≤ D, 0 ≤ w k) ∧
 let W := fun t : ℝ => w 0 + 2*∑ k ∈ Finset.Icc 1 D, w k * Real.cos (2*Real.pi*k*t)
 W 0 = 1 ∧ (∀ t, 0 ≤ W t) ∧ ∀ t ∈ grid H, W t = 0

def e (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (x : ℂ))
def ray (z : ℂ) (y t : ℝ) : ℝ :=
  Real.log ‖(Real.exp t : ℂ) - z‖ -
    (Real.log ‖(Real.exp t : ℂ) * e y - z‖ + Real.log ‖(Real.exp t : ℂ) * e (-y) - z‖) / 2
def dist0 (z : ℂ) : ℝ := |Complex.arg z / (2 * Real.pi)|
def RayLaw : Prop := ∀ z : ℂ, z ≠ 0 → ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 →
  Integrable (ray z y) ∧ (∫ t : ℝ, ray z y t) = 2 * Real.pi^2 * (y^2 - max 0 (y - dist0 z))
def PolyLaw : Prop := ∀ H D : ℕ, ok H D →
  ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ 2*D ∧
    (∀ t y : ℝ, ‖P.eval ((Real.exp t:ℂ) * e y)‖ ≤ ‖P.eval (Real.exp t : ℂ)‖) ∧
    (∀ x ∈ grid H, 2 ≤ P.rootMultiplicity (e x))
def AngleLaw : Prop := ∀ H D : ℕ, ok H D → ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 →
  2 * (∑ x ∈ grid H, max 0 (y-x)) ≤ (D : ℝ) * y^2

def kernel (n : ℕ) (x : ℝ) := if (n:ℝ) ≤ x then x - n - n * Real.log (x/n) else 0
def cost (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, (n.totient:ℝ) / n * kernel n x
def resid (x : ℝ) := 3 / (2 * Real.pi^2) * x^2 - cost x
def MellinLaw (E : ℝ → ℝ) : Prop := ∀ s : ℂ, 2 < s.re →
  IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * (E x:ℂ)) (Set.Ioi 1) ∧
  (∫ x : ℝ in Set.Ioi 1, (x:ℂ)^(-s-1) * (E x:ℂ)) =
     (1/(4*riemannZeta 2))/(s-2) - riemannZeta (s-1) / riemannZeta s / (s^2*(s-1))

end PV
end

noncomputable section
namespace PV
open Finset Polynomial
open scoped Classical

private def Shift (D : ℕ) (w : ℕ → ℝ) : ℂ[X] :=
  C (w 0 : ℂ) * X^D +
    ∑ k ∈ Icc 1 D, (C (w k : ℂ) * X^(D+k) + C (w k : ℂ) * X^(D-k))

private lemma shift_degree (D : ℕ) (w : ℕ → ℝ) : (Shift D w).natDegree ≤ 2*D := by
  unfold Shift
  refine natDegree_add_le_of_degree_le
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega)) ?_
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have h := (mem_Icc.mp hk).2
  exact natDegree_add_le_of_degree_le
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega))

private def Radial (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, ‖p.eval z‖ ≤ (p.eval (‖z‖ : ℂ)).re

private lemma radial_mono (w : ℝ) (hw : 0 ≤ w) (k : ℕ) :
    Radial (C (w : ℂ) * X^k) := by
  intro z
  simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma radial_add {p q : ℂ[X]} (hp : Radial p) (hq : Radial q) :
    Radial (p + q) := by
  intro z
  rw [eval_add, eval_add, Complex.add_re]
  exact (norm_add_le _ _).trans (add_le_add (hp z) (hq z))

private lemma shift_radial (D : ℕ) (w : ℕ → ℝ) (hw : ∀ k ≤ D, 0 ≤ w k) :
    Radial (Shift D w) := by
  refine radial_add (radial_mono _ (hw 0 (Nat.zero_le _)) D) ?_
  intro z
  rw [eval_finsetSum, eval_finsetSum, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have h := hw k (mem_Icc.mp hk).2
  exact radial_add (radial_mono _ h _) (radial_mono _ h _) z

lemma e_ne_zero (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

private lemma shift_pair (D k : ℕ) (hk : k ≤ D) (x : ℝ) :
    e x ^ (D+k) + e x ^ (D-k) =
      e x ^ D * (2 * (Real.cos (2*Real.pi*k*x) : ℂ)) := by
  have hc : 2 * (Real.cos (2*Real.pi*k*x) : ℂ) = e x ^ k + (e x ^ k)⁻¹ := by
    unfold e
    rw [Complex.ofReal_cos, Complex.two_cos, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast
    congr 2 <;> ring
  have hs : e x ^ (D-k) = e x ^ D / e x ^ k := by
    rw [eq_div_iff (pow_ne_zero _ (e_ne_zero x)), ← pow_add, Nat.sub_add_cancel hk]
  rw [hc, mul_add, pow_add, hs, div_eq_mul_inv]

private lemma shift_eval (D : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (Shift D w).eval (e x) = e x ^ D *
      ((w 0 + 2 * ∑ k ∈ Icc 1 D, w k * Real.cos (2*Real.pi*k*x) : ℝ) : ℂ) := by
  simp only [Shift, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]
  rw [mul_add]
  congr 1
  · ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_add, shift_pair D k (mem_Icc.mp hk).2]
    push_cast
    ring

private lemma e_deriv (x : ℝ) :
    HasDerivAt e (e x * (2*(Real.pi : ℂ)*Complex.I)) x := by
  let c := 2 * (Real.pi:ℂ) * Complex.I
  have hd : HasDerivAt (fun y : ℂ => Complex.exp (c*y))
      (Complex.exp (c*x) * c) (x:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id' (x:ℂ)).const_mul c).cexp
  exact hd.comp_ofReal

private lemma double_root (p : ℂ[X]) (hp : p ≠ 0) (D : ℕ) (W : ℝ → ℝ)
    (hW : ∀ y, p.eval (e y) = e y ^ D * (W y : ℂ))
    (hn : ∀ y, 0 ≤ W y) (x : ℝ) (hx : W x = 0) (hd : DifferentiableAt ℝ W x) :
    2 ≤ p.rootMultiplicity (e x) := by
  apply (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr
  constructor
  · exact show p.eval (e x) = 0 by rw [hW, hx, Complex.ofReal_zero, mul_zero]
  · have hmin : IsLocalMin W x := Filter.Eventually.of_forall fun y => hx.le.trans (hn y)
    have hd0 : HasDerivAt W 0 x := by
      simpa only [hmin.deriv_eq_zero] using hd.hasDerivAt
    have hright : HasDerivAt (fun y => p.eval (e y)) 0 x := by
      simp_rw [hW]
      simpa only [hx, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Pi.mul_apply, Pi.pow_apply] using!
        ((e_deriv x).pow D).mul hd0.ofReal_comp
    have hleft := (p.hasDerivAt (e x)).scomp x (e_deriv x)
    have hz : (e x * (2*(Real.pi : ℂ)*Complex.I)) * p.derivative.eval (e x) = 0 :=
      hleft.unique hright
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (e_ne_zero x)
      (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero))

theorem poly_law : PolyLaw := by
  intro H D h
  obtain ⟨w, hw, h0, hn, hr⟩ := h
  let W := fun x : ℝ => w 0 + 2 * ∑ k ∈ Icc 1 D, w k * Real.cos (2*Real.pi*k*x)
  have he : ∀ x, (Shift D w).eval (e x) = e x ^ D * (W x : ℂ) := shift_eval D w
  have h0' : W 0 = 1 := h0
  have hp : Shift D w ≠ 0 := by
    intro hz
    have hval := he 0
    rw [h0', Complex.ofReal_one, mul_one, hz, eval_zero] at hval
    exact pow_ne_zero D (e_ne_zero 0) hval.symm
  refine ⟨Shift D w, hp, shift_degree D w, ?_, ?_⟩
  · intro t y
    have hnorm : ‖(Real.exp t : ℂ) * e y‖ = Real.exp t := by
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t)]
    have hrad := shift_radial D w hw ((Real.exp t : ℂ) * e y)
    rw [hnorm] at hrad
    exact hrad.trans (Complex.re_le_norm _)
  · intro x hx
    apply double_root _ hp D W he hn x (hr x hx)
    unfold W
    fun_prop

end PV
end

noncomputable section
namespace PV
open MeasureTheory Real Set Filter

private def angPhase (x : ℝ) := Complex.exp ((↑(2 * π * x) : ℂ) * Complex.I)

private def angPot (x t : ℝ) : ℝ :=
  -Real.log ‖1 - (Real.exp (-t) : ℂ) * angPhase x‖

private def angTerm (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * π * n * x) / (n : ℝ) * Real.exp (-(n:ℝ) * t)

private lemma angPhase_norm (x : ℝ) : ‖angPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma angPhase_pow_re (x : ℝ) (n : ℕ) :
    ((angPhase x)^n).re = Real.cos (2 * π * n * x) := by
  unfold angPhase
  rw [← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Real.exp_zero,one_mul]
  ring_nf

private lemma angSeries (x t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => angTerm x n t) (angPot x t) := by
  have h : ‖(Real.exp (-t) : ℂ) * angPhase x‖ < 1 := by
    rw [norm_mul,angPhase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg
       (Real.exp_pos _).le,Real.exp_lt_one_iff]
    exact neg_neg_of_pos ht
  have hs := ((Complex.hasSum_iff _ _).mp (Complex.hasSum_taylorSeries_neg_log h)).1
  rw [Complex.neg_re,Complex.log_re] at hs
  unfold angPot
  convert hs using 1
  funext n
  rw [mul_pow,← Complex.ofReal_natCast,Complex.div_ofReal_re,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    angPhase_pow_re,← Real.exp_nat_mul,mul_neg,← neg_mul]
  unfold angTerm
  ring

private lemma angTerm_int (x : ℝ) (n : ℕ) :
    Integrable (angTerm x n) (volume.restrict (Ioi 0)) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · unfold angTerm; simp
  · exact Integrable.const_mul (integrableOn_exp_mul_Ioi
      (a := -(n:ℝ)) (by exact neg_lt_zero.mpr (Nat.cast_pos.mpr hn)) 0) _

private lemma angTerm_eval (x : ℝ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), angTerm x n t) =
        1 / (n : ℝ)^2 * Real.cos (2 * π * n * x) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [angTerm]
  · unfold angTerm
    rw [integral_const_mul,integral_exp_mul_Ioi
      (a := -(n:ℝ)) (by exact neg_lt_zero.mpr (Nat.cast_pos.mpr hn)),mul_zero,Real.exp_zero]
    ring

private lemma angTerm_dom (x : ℝ) (n : ℕ) (t : ℝ) :
    ‖angTerm x n t‖ ≤ angTerm 0 n t := by
  unfold angTerm
  rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_zero,Real.cos_zero]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Nat.cast_nonneg _))
    (Real.exp_pos _).le

private lemma angTerm_sum (x : ℝ) :
    Summable fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖angTerm x n t‖ := by
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
    (fun n => ?_) hasSum_zeta_two.summable
  have h := integral_mono (angTerm_int x n).norm (angTerm_int 0 n) (angTerm_dom x n)
  simpa only [angTerm_eval,mul_zero,Real.cos_zero,mul_one] using h

private lemma angCos (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^2 * Real.cos (2 * π * n * x))
      (π^2 * (x^2 - |x| + 1/6)) := by
  have hs := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := |x|) ⟨abs_nonneg _,hx⟩
  rw [mul_one,show (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval |x| =
      bernoulliFun 2 |x| from rfl,bernoulliFun_two,sq_abs] at hs
  convert hs using 1
  · funext n
    rw [← Real.cos_abs (2 * π * n * x),abs_mul,abs_of_nonneg
      (show 0 ≤ 2 * π * n by positivity)]
  · rw [show (Nat.factorial 2:ℝ) = 2 by norm_num [Nat.factorial]]
    ring

private lemma angPot_eval (x : ℝ) (hx : |x| ≤ 1) :
    (∫ t in Ioi (0:ℝ), angPot x t) = π^2 * (x^2 - |x| + 1/6) := by
  have h := hasSum_integral_of_summable_integral_norm (angTerm_int x) (angTerm_sum x)
  have hEq : (fun t => ∑' n, angTerm x n t) =ᵐ[volume.restrict (Ioi (0:ℝ))] angPot x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (angSeries x t ht).tsum_eq
  rw [← integral_congr_ae hEq]
  simp_rw [angTerm_eval] at h
  exact h.unique (angCos x hx)

private lemma angPot_int (x : ℝ) : IntegrableOn (angPot x) (Ioi 0) := by
  have hzero : Integrable (angPot 0) (volume.restrict (Ioi 0)) := by
    by_contra h
    have hv := angPot_eval 0 (by simp)
    rw [integral_undef h] at hv
    norm_num at hv
  refine hzero.mono' ?_ ?_
  · unfold angPot
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (angSeries x t ht).norm_le_of_bounded (angSeries 0 t ht) (fun n => angTerm_dom x n t)

private def angShift (a x t : ℝ) : ℝ := angPot x |t-a|

private lemma angShift_int (a x : ℝ) : Integrable (angShift a x) := by
  have hp : IntegrableOn (fun t => angPot x |t|) (Ioi (0:ℝ)) := by
    refine (angPot_int x).congr_fun ?_ measurableSet_Ioi
    intro t ht
    change angPot x t = angPot x |t|
    rw [abs_of_pos (show 0 < t from ht)]
  have hn : IntegrableOn (fun t => angPot x |t|) (Iic (0:ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h : IntegrableOn (angPot x) (Ioi (-(0:ℝ))) := by simpa using angPot_int x
    refine h.comp_neg_Iio.congr_fun ?_ measurableSet_Iio
    intro t ht
    change angPot x (-t) = angPot x |t|
    rw [abs_of_neg (show t < 0 from ht)]
  have h := hn.union hp
  rw [Iic_union_Ioi,integrableOn_univ] at h
  exact h.comp_sub_right a

private lemma angShift_eval (a x : ℝ) (hx : |x| ≤ 1) :
    (∫ t : ℝ, angShift a x t) = 2 * π^2 * (x^2 - |x| + 1/6) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun t => angPot x |t|) a
  rw [integral_comp_abs,angPot_eval x hx,← mul_assoc] at h
  exact h


private lemma angPhase_e (x : ℝ) : angPhase x = e x := by
  unfold angPhase e
  congr 1
  push_cast
  ring

private lemma angPhase_add (x y : ℝ) : angPhase x * angPhase y = angPhase (x+y) := by
  unfold angPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma angPot_neg (x t : ℝ) (ht : 0 < t) : angPot (-x) t = angPot x t := by
  refine (angSeries (-x) t ht).unique ?_
  simpa only [angTerm,mul_neg,Real.cos_neg] using angSeries x t ht

private lemma angFactor (a b x y : ℝ) (hab : b < a) :
    Real.log ‖(Real.exp a : ℂ) * angPhase x - (Real.exp b : ℂ) * angPhase y‖ =
    a - angPot (y-x) (a-b) := by
  have he : (Real.exp a : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos a).ne'
  have hφ : angPhase x ≠ 0 := Complex.exp_ne_zero _
  have h : ‖(Real.exp (-(a-b)) : ℂ) * angPhase (y-x)‖ < 1 := by
    rw [norm_mul,angPhase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (sub_pos.mpr hab)
  have hn : (1 - (Real.exp (-(a-b)) : ℂ) * angPhase (y-x)) ≠ 0 := by
    intro h'
    rw [← sub_eq_zero.mp h',norm_one] at h
    exact lt_irrefl _ h
  have hw : (Real.exp a : ℂ) * angPhase x *
      ((Real.exp (-(a-b)) : ℂ) * angPhase (y-x)) = (Real.exp b : ℂ) * angPhase y := by
    rw [mul_mul_mul_comm,← Complex.ofReal_mul,← Real.exp_add,angPhase_add,
      show x+(y-x) = y by ring,show a+ -(a-b) = b by ring]
  rw [← hw,← mul_one_sub,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero he hφ))
    (norm_ne_zero_iff.mpr hn),norm_mul,angPhase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,angPot,sub_neg_eq_add]

private lemma angDist (a t x y : ℝ) (h : t ≠ a) :
    Real.log ‖(Real.exp t : ℂ) * angPhase y - (Real.exp a : ℂ) * angPhase x‖ =
      max t a - angShift a (x-y) t := by
  rcases h.lt_or_gt with h|h
  · rw [norm_sub_rev,angFactor _ _ _ _ h,max_eq_right h.le,angShift,
      abs_of_neg (sub_neg.mpr h),neg_sub,← neg_sub x y,angPot_neg _ _ (sub_pos.mpr h)]
  · rw [angFactor _ _ _ _ h,max_eq_left h.le,angShift,abs_of_pos (sub_pos.mpr h)]

private lemma angDelta (x y : ℝ) (hy : 0 ≤ y) :
    |x-y| + |x+y| = 2*|x| + 2 * max 0 (y - |x|) := by
  rcases le_total x 0 with hn|hp
  · rw [abs_of_nonpos hn,abs_of_nonpos (sub_nonpos.mpr (hn.trans hy))]
    rcases le_total (x+y) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg h,max_eq_right (by linarith)]
      ring
  · rw [abs_of_nonneg hp,abs_of_nonneg (add_nonneg hp hy)]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      ring

private lemma angMain (a x y : ℝ) (hx : |x| ≤ 1/2) (hy : 0 ≤ y) (h' : y ≤ 1/2) :
    (∫ t : ℝ, (angShift a (x-y) t + angShift a (x+y) t) / 2 - angShift a x t) =
      2 * π^2 * (y^2 - max 0 (y - |x|)) := by
  have h1 : |x-y| ≤ 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg hy];linarith)
  have h2 : |x+y| ≤ 1 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hy];linarith)
  have hi : Integrable (fun t => (angShift a (x-y) t + angShift a (x+y) t) / 2) :=
    ((angShift_int a (x-y)).add (angShift_int a (x+y))).div_const 2
  rw [integral_sub hi (angShift_int a x),integral_div,integral_add (angShift_int _ _) (angShift_int _ _),
    angShift_eval _ _ h1,angShift_eval _ _ h2,angShift_eval _ x (by linarith)]
  rw [show |x-y| = 2*|x| + 2*max 0 (y-|x|) - |x+y| by linarith [angDelta x y hy]]
  ring

theorem ray_law : RayLaw := by
  intro z hz y hy h'
  let x := z.arg / (2 * π)
  let a := Real.log ‖z‖
  have hx : |x| ≤ 1/2 := by
    rw [show x = z.arg / (2*π) by rfl,abs_div,abs_of_pos (show 0 < 2*π by positivity),
      div_le_iff₀ (by positivity)]
    linarith [Complex.abs_arg_le_pi z]
  have hz' : (Real.exp a : ℂ) * angPhase x = z := by
    unfold a angPhase x
    rw [Real.exp_log (norm_pos_iff.mpr hz),mul_div_cancel₀ _
      (show 2*π ≠ 0 by positivity),Complex.norm_mul_exp_arg_mul_I]
  have ha : (fun t => (angShift a (x-y) t + angShift a (x+y) t) / 2 - angShift a x t)
      =ᵐ[volume] ray z y := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by rw [ae_iff]; simp] with t ht
    have h (b : ℝ) : Real.log ‖(Real.exp t : ℂ) * e b - z‖ =
        max t a - angShift a (x-b) t := by
      simpa only [hz',angPhase_e b] using angDist a t x b ht
    have h0 := h 0
    rw [show e 0 = 1 by simp [e],mul_one,sub_zero] at h0
    rw [ray,h0,h y,h (-y),sub_neg_eq_add]
    ring
  exact ⟨((((angShift_int a (x-y)).add (angShift_int a (x+y))).div_const 2).sub
      (angShift_int a x)).congr ha,
    (integral_congr_ae ha.symm).trans (angMain a x y hx hy h')⟩

end PV
end

noncomputable section
namespace PV
open Finset MeasureTheory Polynomial
open scoped Classical

private lemma angle_grid_mem {H : ℕ} {x : ℝ} (hx : x ∈ grid H) :
    (0 < x ∧ x < 1) ∧ 1-x ∈ grid H := by
  obtain ⟨d, hd, h⟩ := mem_biUnion.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  obtain ⟨ha, had⟩ := mem_Ico.mp ha
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hd',
     (div_lt_one hd').mpr (by exact_mod_cast had)⟩,
     mem_biUnion.mpr ⟨d, hd, mem_image.mpr ⟨d-a, mem_Ico.mpr (by omega), ?_⟩⟩⟩
  rw [Nat.cast_sub had.le, sub_div, div_self hd'.ne']

private lemma phase_arg (x : ℝ) (hx : -(1/2) < x) (hx' : x ≤ 1/2) :
    Complex.arg (e x) / (2*Real.pi) = x := by
  have him : (2*(Real.pi:ℂ)*Complex.I*(x:ℂ)).im = 2*Real.pi*x := by simp
  have hl := mul_lt_mul_of_pos_left hx Real.two_pi_pos
  have hr := mul_le_mul_of_nonneg_left hx' Real.two_pi_pos.le
  rw [e, ← Complex.log_im, Complex.log_exp (by rw [him]; linarith)
      (by rw [him]; linarith), him, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private lemma phase_sub (x y : ℝ) : e (x-y) = e x / e y := by
  rw [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
  rfl

private lemma phase_inj (H : ℕ) : Set.InjOn e ↑(grid H) := by
  intro x hx u hu hxu
  obtain ⟨hx0, hx1⟩ := (angle_grid_mem hx).1
  obtain ⟨hu0, hu1⟩ := (angle_grid_mem hu).1
  have h := phase_arg (x-1/2) (by linarith) (by linarith)
  have k := phase_arg (u-1/2) (by linarith) (by linarith)
  rw [phase_sub, hxu, ← phase_sub, k] at h
  linarith

private def anglePenalty (y : ℝ) (z : ℂ) := if z = 0 then 0 else max 0 (y - dist0 z)

private lemma anglePenalty_nonneg (y : ℝ) (z : ℂ) : 0 ≤ anglePenalty y z := by
  unfold anglePenalty
  split
  · exact le_rfl
  · exact le_max_left _ _

private lemma anglePenalty_grid {H : ℕ} {x : ℝ} (hx : x ∈ grid H)
    {y : ℝ} (hy : y ≤ 1/2) :
    anglePenalty y (e x) = max 0 (y-x) + max 0 (y-(1-x)) := by
  obtain ⟨hx0, hx1⟩ := (angle_grid_mem hx).1
  rw [anglePenalty, ite_eq_right (e_ne_zero x), dist0]
  by_cases hm : x ≤ 1/2
  · rw [phase_arg x (by linarith) hm, abs_of_pos hx0,
      max_eq_left (show y-(1-x) ≤ 0 by linarith), add_zero]
  · have he : e (x-1) = e x := by
      rw [phase_sub, show e 1 = 1 by
        rw [e, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I], div_one]
    rw [← he, phase_arg (x-1) (by linarith) (by linarith),
      abs_of_neg (by linarith), neg_sub, max_eq_left (show y-x ≤ 0 by linarith), zero_add]

private lemma anglePenalty_sum (H : ℕ) {y : ℝ} (hy : y ≤ 1/2) :
    (∑ x ∈ grid H, anglePenalty y (e x)) = 2 * ∑ x ∈ grid H, max 0 (y-x) := by
  rw [sum_congr rfl (fun _ hx => anglePenalty_grid hx hy), sum_add_distrib, two_mul]
  congr 1
  refine sum_nbij' (fun x => 1-x) (fun x => 1-x)
    (fun _ hx => (angle_grid_mem hx).2) (fun _ hx => (angle_grid_mem hx).2)
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)

private lemma anglePenalty_lower (p : ℂ[X]) (H : ℕ)
    (hg : ∀ x ∈ grid H, 2 ≤ p.rootMultiplicity (e x)) {y : ℝ} (hy : y ≤ 1/2) :
    4 * (∑ x ∈ grid H, max 0 (y-x)) ≤
      ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * anglePenalty y z := by
  have hs : (grid H).image e ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    rw [count_roots]
    exact lt_of_lt_of_le (by decide : 0 < 2) (hg x hx)
  calc
    _ = 2 * (∑ x ∈ grid H, anglePenalty y (e x)) := by
      rw [anglePenalty_sum H hy]; ring
    _ ≤ ∑ z ∈ (grid H).image e, (p.rootMultiplicity z : ℝ) * anglePenalty y z := by
      rw [sum_image (phase_inj H), mul_sum]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hg x hx) (anglePenalty_nonneg y _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun z _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (anglePenalty_nonneg y z)

private lemma angle_log (p : ℂ[X]) (hp : p ≠ 0) (u : ℂ)
    (hu : ∀ z ∈ p.roots.toFinset, u ≠ z) :
    0 < ‖p.eval u‖ ∧ Real.log ‖p.eval u‖ = Real.log ‖p.leadingCoeff‖ +
      ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * Real.log ‖u-z‖ := by
  constructor
  · exact norm_pos_iff.mpr fun he => hu u
      (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)) rfl
  have h : ∀ z ∈ p.roots.toFinset, ‖(u-z) ^ p.roots.count z‖ ≠ 0 :=
    fun z hz => norm_ne_zero_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hu z hz)))
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, prod_multiset_map_count,
    norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp))
      (prod_ne_zero_iff.mpr h), Real.log_prod h]
  simp only [norm_pow, Real.log_pow, count_roots]

private lemma angle_ray_nonneg (p : ℂ[X]) (hp : p ≠ 0)
    (hm : ∀ t y : ℝ, ‖p.eval ((Real.exp t:ℂ) * e y)‖ ≤ ‖p.eval (Real.exp t : ℂ)‖)
    (y : ℝ) :
    ∀ᵐ t : ℝ, 0 ≤ ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * ray z y t := by
  let T := p.roots.toFinset.image fun z => Real.log ‖z‖
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (T.measure_zero volume)] with t ht
  have ha (u : ℂ) (hu : ‖u‖ = Real.exp t) : ∀ z ∈ p.roots.toFinset, u ≠ z := by
    intro z hz h
    apply ht
    exact mem_image.mpr ⟨z, hz, by rw [← h, hu, Real.log_exp]⟩
  have hnorm : ‖(Real.exp t:ℂ)‖ = Real.exp t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
  have h0 := (angle_log p hp _ (ha _ hnorm)).2
  have h (v : ℝ) := angle_log p hp ((Real.exp t:ℂ) * e v)
    (ha _ (by rw [norm_mul, norm_e, mul_one, hnorm]))
  have hl := Real.log_le_log (h y).1 (hm t y)
  have hr := Real.log_le_log (h (-y)).1 (hm t (-y))
  rw [(h y).2, h0] at hl
  rw [(h (-y)).2, h0] at hr
  simp only [ray, mul_sub, mul_div_assoc', mul_add, sum_sub_distrib,
    sum_add_distrib, ← sum_div]
  linarith

private lemma angle_integrable (hR : RayLaw) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (z : ℂ) :
    Integrable (ray z y) ∧
      (∫ t : ℝ, ray z y t) ≤ 2 * Real.pi^2 * (y^2 - anglePenalty y z) := by
  by_cases hz : z = 0
  · subst z
    have he : ray 0 y = fun _ => 0 := by
      funext t
      simp only [ray, sub_zero, norm_mul, norm_e, mul_one]
      ring
    rw [he]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [integral_zero, anglePenalty, ite_true, sub_zero]
    positivity
  · rw [anglePenalty, ite_eq_right hz]
    exact ⟨(hR z hz y hy hy').1, (hR z hz y hy hy').2.le⟩

private lemma anglePenalty_upper (hR : RayLaw) (p : ℂ[X]) (hp : p ≠ 0)
    (hm : ∀ t y : ℝ, ‖p.eval ((Real.exp t:ℂ) * e y)‖ ≤ ‖p.eval (Real.exp t : ℂ)‖)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    (∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * anglePenalty y z) ≤
      (p.natDegree : ℝ) * y^2 := by
  have hr := angle_integrable hR hy hy'
  have h : 0 ≤ 2 * Real.pi^2 *
      ((∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ)) * y^2 -
        ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * anglePenalty y z) := by
    calc
      _ ≤ ∫ t : ℝ, ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) * ray z y t :=
        integral_nonneg_of_ae (angle_ray_nonneg p hp hm y)
      _ ≤ ∑ z ∈ p.roots.toFinset, (p.rootMultiplicity z : ℝ) *
          (2 * Real.pi^2 * (y^2 - anglePenalty y z)) := by
        rw [integral_finsetSum _ (fun z _ => (hr z).1.const_mul _)]
        exact sum_le_sum fun z _ => by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hr z).2 (Nat.cast_nonneg _)
      _ = _ := by
        rw [sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  have hc : (∑ z ∈ p.roots.toFinset, p.rootMultiplicity z) ≤ p.natDegree := by
    simp_rw [← count_roots]
    rw [Multiset.toFinset_sum_count_eq]
    exact p.card_roots'
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _))

theorem angle_law (hR : RayLaw) (hp : PolyLaw) : AngleLaw := by
  intro H D h y hy hy'
  obtain ⟨p, hp, hd, hm, hg⟩ := hp H D h
  have hdeg : (p.natDegree : ℝ) ≤ 2*D := by exact_mod_cast hd
  have h := (anglePenalty_lower p H hg hy').trans ((anglePenalty_upper hR p hp hm hy hy').trans
    (mul_le_mul_of_nonneg_right hdeg (sq_nonneg _)))
  linarith

end PV
end

noncomputable section
namespace PV
open Finset Real Filter
open scoped Classical

lemma grid_upper (H : ℕ) :
    ((grid H).card : ℝ) ≤ ∑ d ∈ Icc 1 H, (d.totient : ℝ) := by
  let S (d : ℕ) := ((Finset.range d).filter (fun i => d.Coprime i)).image
    (fun i : ℕ => (i:ℝ)/(d:ℝ))
  have sub : grid H ⊆ (Icc 1 H).biUnion S := by
    intro x hx
    obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, had⟩ := mem_Ico.mp ha
    let g := Nat.gcd d a
    have hg : 0 < g := Nat.gcd_pos_of_pos_right d ha
    have hdg : g ∣ d := Nat.gcd_dvd_left _ _
    have hag : g ∣ a := Nat.gcd_dvd_right _ _
    have hl : (a/g : ℕ) < (d/g : ℕ) := (Nat.div_lt_div_right hg.ne' hdg).mpr had
    refine mem_biUnion.mpr ⟨d/g, mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl,
      (Nat.div_le_self _ _).trans (mem_Icc.mp hd).2⟩,
      mem_image.mpr ⟨(a/g : ℕ), mem_filter.mpr ⟨mem_range.mpr hl, Nat.coprime_div_gcd_div_gcd hg⟩, ?_⟩⟩
    rw [Nat.cast_div hag (by positivity : (g:ℝ) ≠ 0), Nat.cast_div hdg (by positivity : (g:ℝ) ≠ 0)]
    exact div_div_div_cancel_right₀ (by positivity : (g:ℝ) ≠ 0) _ _
  have h : (grid H).card ≤ ∑ d ∈ Icc 1 H, d.totient :=
    (card_le_card sub).trans (Finset.card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  exact_mod_cast h

private def rowIdx (H : ℕ) (x : ℝ) (j : ℕ) :=
  ((Finset.range j).filter fun a => j.Coprime a) ×ˢ
    Ico ⌈(H:ℝ)/x⌉₊ (H/j - 1)
private def samples (H : ℕ) (x : ℝ) := (Icc 1 ⌊x⌋₊).sigma (rowIdx H x)
private abbrev Frac := Σ _ : ℕ, ℕ × ℕ
private def dn (p : Frac) := p.2.1 + (p.2.2+1)*p.1
private def val (p : Frac) := (p.1:ℝ) / dn p

private lemma samp_props {H : ℕ} {x : ℝ} (hx : 1 ≤ x) (hH : 2*x ≤ (H:ℝ))
    (p : Frac) (hp : p ∈ samples H x) :
    1 ≤ p.1 ∧ p.2.1 < p.1 ∧ p.1.Coprime (dn p) ∧ p.1 < dn p ∧ dn p ≤ H := by
  rcases p with ⟨j,a,w⟩
  simp only [samples, rowIdx, mem_sigma, mem_Icc, mem_product, mem_filter, mem_range, mem_Ico] at hp
  obtain ⟨⟨hj,_⟩, ⟨ha,hc⟩, hw,hw'⟩ := hp
  have h1 : 2 ≤ w := by
    have ht : (2:ℝ) ≤ w := calc
      (2:ℝ) ≤ H/x := (le_div_iff₀ (by linarith : 0 < x)).mpr hH
      _ ≤ _ := (Nat.le_ceil _).trans (by exact_mod_cast hw)
    exact_mod_cast ht
  have h2 : w+2 ≤ H/j := by omega
  have hd := (Nat.le_div_iff_mul_le hj).mp h2
  simp only [dn]
  refine ⟨hj, ha, (Nat.coprime_add_mul_right_right j a (w+1)).mpr hc, ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma samp_inj (H : ℕ) (x : ℝ) (hx : 1 ≤ x) (hH : 2*x ≤ (H:ℝ)) :
    Set.InjOn val ↑(samples H x) := by
  intro p hp q hq hv
  obtain ⟨hp', hap, hcp, hdp, _⟩ := samp_props hx hH p hp
  obtain ⟨hq', haq, hcq, hdq, _⟩ := samp_props hx hH q hq
  have hd1 : 0 < dn p := by omega
  have hd2 : 0 < dn q := by omega
  have h : p.1 * dn q = q.1 * dn p := by
    have h := (div_eq_div_iff (by positivity : (dn p:ℝ) ≠ 0)
      (by positivity : (dn q:ℝ) ≠ 0)).mp hv
    exact_mod_cast h
  have eq : p.1 = q.1 := Nat.dvd_antisymm
    (hcp.dvd_of_dvd_mul_right (h ▸ dvd_mul_right p.1 (dn q) : p.1 ∣ q.1 * dn p))
    (hcq.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right q.1 (dn p) : q.1 ∣ p.1 * dn q))
  have eqd : dn p = dn q := Nat.eq_of_mul_eq_mul_left hp' (by
    simpa only [eq] using h.symm)
  have aux (v : Frac) (hj : 1 ≤ v.1) (ha : v.2.1 < v.1) :
      dn v / v.1 = v.2.2+1 ∧ dn v % v.1 = v.2.1 :=
    (Nat.div_mod_unique hj).mpr ⟨by simp [dn, mul_comm], ha⟩
  have h1 := aux p hp' hap
  have h2 := aux q hq' haq
  rw [eqd, eq] at h1
  have h3 := h1.1.symm.trans h2.1
  have h4 := h1.2.symm.trans h2.2
  rcases p with ⟨j,a,w⟩
  rcases q with ⟨k,b,z⟩
  dsimp at eq h3 h4
  simp [eq, h4, Nat.succ.inj h3]

lemma grid_weighted (H : ℕ) (x : ℝ) (hx : 1 ≤ x) (hH : 2*x ≤ (H:ℝ)) :
    (∑ j ∈ Icc 1 ⌊x⌋₊, (j.totient:ℝ) *
      ∑ w ∈ Ico ⌈(H:ℝ)/x⌉₊ (H/j - 1), (x / H - 1 / ((w:ℝ)+1))) ≤
       ∑ t ∈ grid H, max 0 (x / H - t) := by
  let f (p : Frac) := x / H - 1 / ((p.2.2:ℝ)+1)
  have hsum : (∑ j ∈ Icc 1 ⌊x⌋₊, (j.totient:ℝ) *
      ∑ w ∈ Ico ⌈(H:ℝ)/x⌉₊ (H/j - 1), (x / H - 1 / ((w:ℝ)+1))) =
      ∑ p ∈ samples H x, f p := by
    rw [samples, Finset.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    unfold rowIdx
    rw [Finset.sum_product]
    simp only [f, Finset.sum_const, nsmul_eq_mul, Nat.totient_eq_card_coprime]
  rw [hsum]
  refine Finset.sum_le_sum_of_injOn val (samp_inj H x hx hH) ?_ ?_
    (fun _ _ _ => le_max_left _ _)
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hj, _, _, hl, hu⟩ := samp_props hx hH p hp
    exact mem_biUnion.mpr ⟨dn p, mem_Icc.mpr ⟨by omega, hu⟩,
      mem_image.mpr ⟨p.1, mem_Ico.mpr ⟨hj,hl⟩, rfl⟩⟩
  · intro p hp
    obtain ⟨hj, _, _, hl, _⟩ := samp_props hx hH p hp
    have hd : 0 < dn p := by omega
    refine le_trans (sub_le_sub_left ?_ _) (le_max_right _ _)
    change (p.1 : ℝ) / dn p ≤ 1 / ((p.2.2 : ℝ) + 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast (Nat.le_add_left ((p.2.2+1)*p.1) p.2.1)

private lemma harm_piece {l m : ℕ} (hl : 0 < l) (hm : l ≤ m) :
    ∑ w ∈ Ico l m, 1 / ((w:ℝ)+1) ≤ log (m:ℝ) - log (l:ℝ) := by
  rw [← Finset.sum_Ico_sub (fun i : ℕ => Real.log i) hm]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw' : 0 < w := hl.trans_le (mem_Ico.mp hw).1
  push_cast
  rw [← Real.log_div (by positivity) (by positivity)]
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  field_simp
  ring

lemma grid_row (H j : ℕ) (x : ℝ) (hx : 1 ≤ x) (hH : 2*x ≤ (H:ℝ))
    (hj : j ∈ Icc 1 ⌊x⌋₊) :
    kernel j x / j - 3*x/H ≤
      ∑ w ∈ Ico ⌈(H:ℝ)/x⌉₊ (H/j - 1), (x / H - 1 / ((w:ℝ)+1)) := by
  have hx' : 0 < x := by linarith
  have hHp : 0 < (H:ℝ) := by linarith
  obtain ⟨hj1,hjx⟩ := mem_Icc.mp hj
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj1
  have hle := (Nat.le_floor_iff (by positivity : 0 ≤ x)).mp hjx
  let l := ⌈(H:ℝ)/x⌉₊
  let m := H/j - 1
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hl' : (H:ℝ)/x ≤ l := Nat.le_ceil _
  have hu : (l:ℝ) ≤ (H:ℝ)/x + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (H:ℝ)/x)).le
  have hm : (m:ℝ) ≤ (H:ℝ)/j := by
    rw [le_div_iff₀ hjp]
    exact_mod_cast (Nat.le_div_iff_mul_le hj1).mp (Nat.sub_le (H/j) 1)
  have hlo : (H:ℝ)/j ≤ (m:ℝ)+2 := by
    have hnat : H < (m+2)*j := (Nat.div_lt_iff_lt_mul hj1).mp (by unfold m; omega)
    rw [div_le_iff₀ hjp]
    exact_mod_cast hnat.le
  simp only [kernel, hle, ↓reduceIte]
  have hk : ((x-j-j*log (x/j))/j:ℝ) = x/j-1-log (x/j) := by
    field_simp
  rw [hk, sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have hcnt : ((H:ℝ)/j-2) - ((H:ℝ)/x+1) ≤ ((m-l:ℕ):ℝ) :=
    (sub_le_sub (by linarith : (H:ℝ)/j-2 ≤ m) hu).trans (by
      by_cases h : l ≤ m
      · rw [Nat.cast_sub h]
      · have hm' : (m:ℝ) ≤ l := by exact_mod_cast (le_of_not_ge h)
        exact (sub_nonpos.mpr hm').trans (by positivity))
  have hnum := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ x/H)
  have heq : ((H/j - 2) - (H/x + 1)) * (x/H) = x/j - 1 - 3*x/H := by
    field_simp
    ring
  rw [heq] at hnum
  have hlog : (∑ w ∈ Ico l m, 1 / ((w:ℝ)+1)) ≤ log (x/j) := by
    by_cases h : l ≤ m
    · have hmp : 0 < m := hl.trans_le h
      refine (harm_piece hl h).trans ?_
      rw [← Real.log_div (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) hjp, mul_comm x]
      exact ((le_div_iff₀ hjp).mp hm).trans ((div_le_iff₀ hx').mp hl')
    · rw [Ico_eq_empty_of_le (le_of_not_ge h), sum_empty]
      exact Real.log_nonneg ((one_le_div hjp).mpr hle)
  rw [sub_right_comm]
  exact sub_le_sub hnum hlog

end PV
end

noncomputable section
namespace PV
open Finset Real Filter Topology
open scoped Classical

def Target : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 2 ≤ h ∧ ∀ H : ℕ, h ≤ H →
    ∃ D : ℕ, ok H D ∧ (∀ j < D, ¬ ok H j) ∧ |(D:ℝ)/(grid H).card - 1| < ε

private def toll (x : ℝ) := (∑ j ∈ Icc 1 ⌊x⌋₊, (j.totient : ℝ)) * (3*x)
lemma finite_cost (hA : AngleLaw) {H D : ℕ} (hok : ok H D)
    {x : ℝ} (hx : 1 ≤ x) (hH : 2*x ≤ (H:ℝ)) :
    cost x ≤ D / ((H:ℝ)^2) * (x^2/2) + toll x / H := by
  have hhp : 0 < (H:ℝ) := by linarith
  have h := hA H D hok (x/H) (div_nonneg (by linarith) hhp.le)
    (by rw [div_le_iff₀ hhp]; linarith)
  have b : cost x - toll x / H ≤ ∑ t ∈ grid H, max 0 (x/H-t) := by
    refine le_trans ?_ (grid_weighted H x hx hH)
    rw [cost, toll, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (grid_row H j x hx hH hj)
      (Nat.cast_nonneg j.totient))
    ring
  have eq : (D:ℝ) * (x/H)^2 = 2*(D / ((H:ℝ)^2) * (x^2/2)) := by rw [div_pow]; ring
  linarith only [b, h, eq]

private lemma grid_nonempty {H : ℕ} (hH : 2 ≤ H) : 0 < ((grid H).card : ℝ) := by
  have h : (1:ℝ)/2 ∈ grid H := mem_biUnion.mpr ⟨2, mem_Icc.mpr ⟨le_rfl,hH⟩,
    mem_image.mpr ⟨1, mem_Ico.mpr ⟨le_rfl, by decide⟩, by norm_num⟩⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨_,h⟩ : 0 < (grid H).card)

private lemma degree_cap {H D : ℕ} (hH : 2 ≤ H) {ε : ℝ} (hε : 0 < ε)
    (hd : |(D:ℝ)/(grid H).card - 1| < ε) {C : ℝ}
    (ht : |(∑ j ∈ Icc 1 H, (j.totient:ℝ)) - 3/π^2*(H:ℝ)^2| ≤ C*H*log H) :
    D / ((H:ℝ)^2) ≤ (1+ε) * (3/π^2 + C * (log H / H)) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hb : (D:ℝ) / (grid H).card ≤ 1 + ε := by
    linarith only [(abs_lt.mp hd).2]
  have hu : ((grid H).card:ℝ) ≤ 3/π^2*(H:ℝ)^2 + C*H*log H := by
    exact (grid_upper H).trans (by linarith only [(abs_le.mp ht).2])
  rw [div_le_iff₀ (by positivity)]
  refine ((div_le_iff₀ (grid_nonempty hH)).mp hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+ε)).trans (le_of_eq ?_)
  field_simp

lemma resid_nonneg (hA : AngleLaw) (hT : Target) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ resid x := by
  obtain ⟨C,_,hC⟩ := Conjectures.Goldbach.Mertens1874TotientSummatoryAsymptotic
  have hh : ∀ ε : ℝ, 0 < ε → cost x ≤ (1+ε)*(3/π^2)*(x^2/2) := by
    intro ε he
    obtain ⟨h,hh,hd⟩ := hT ε he
    have tc : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have tlog : Tendsto (fun H : ℕ => log H / (H:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tc
    have ta : Tendsto (fun H : ℕ => (1+ε) * (3/π^2 + C * (log H / H)) * (x^2/2) + toll x / H)
        atTop (𝓝 ((1+ε)*(3/π^2)*(x^2/2))) := by
      have th : Tendsto (fun H : ℕ => toll x / (H:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tc
      simpa only [mul_zero, add_zero] using
        ((((tlog.const_mul C).const_add (3/π^2)).const_mul (1+ε)).mul_const (x^2/2)).add th
    apply ge_of_tendsto ta
    filter_upwards [eventually_ge_atTop h, tc.eventually (eventually_ge_atTop (2*x))]
      with H hH hHx
    obtain ⟨D, hok, _, hD⟩ := hd H hH
    refine (finite_cost hA hok hx hHx).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (degree_cap (hh.trans hH) he hD (hC H (hh.trans hH))) (by positivity)) le_rfl
  have tε : Tendsto (fun ε : ℝ => (1+ε)*(3/π^2)*(x^2/2)) (𝓝[>] (0:ℝ))
      (𝓝 ((1+0)*(3/π^2)*(x^2/2))) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).const_add 1).mul_const (3/π^2)).mul_const (x^2/2)
  have hh' := ge_of_tendsto tε (eventually_mem_nhdsWithin.mono (fun a ha => hh a ha))
  unfold resid
  apply sub_nonneg.mpr
  refine hh'.trans_eq ?_
  ring
end PV
end

noncomputable section
namespace PV

theorem phi_series (s : ℂ) (hs : 2 < s.re) :
    HasSum (fun n : ℕ => (n.totient:ℂ) / (n:ℂ)^s) (riemannZeta (s-1) / riemannZeta s) := by
  let f : ℕ → ℂ := fun n => (n.totient : ℂ)
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hf : LSeriesSummable f s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1,fun n _ => ?_⟩
    rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,one_mul]
    unfold f
    rw [Complex.norm_natCast]
    exact Nat.cast_le.mpr (Nat.totient_le n)
  have hc : LSeries.convolution f 1 = fun n : ℕ => (n : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    simp only [f,Pi.one_apply,mul_one]
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => (d.totient : ℂ))]
    exact_mod_cast Nat.sum_totient n
  have hv : LSeries f s = riemannZeta (s-1) / riemannZeta s := by
    rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h1),← LSeries_one_eq_riemannZeta h1,
      ← LSeries_convolution' hf (LSeriesSummable_one_iff.mpr h1),hc,
      ← LSeries_one_eq_riemannZeta h2]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero,LSeries.term_zero]
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,Pi.one_apply,
      Complex.cpow_sub _ _ (show (n:ℂ) ≠ 0 by exact_mod_cast hn),Complex.cpow_one,
      one_div,inv_div]
  have h : HasSum (LSeries.term f s) (LSeries f s) := hf.LSeriesHasSum
  rw [hv] at h
  have hz : s ≠ 0 := fun h0 => by rw [h0,Complex.zero_re] at hs; linarith
  rw [funext (LSeries.term_of_ne_zero' hz f)] at h
  exact h

end PV
end

noncomputable section
namespace PV
open MeasureTheory Real Set Filter Topology

private def kRaw (b x : ℝ) := x - b - b * Real.log (x / b)

private def kIntegrand (s : ℂ) (b x : ℝ) : ℂ := (x:ℂ)^(-s-1) * (kRaw b x:ℂ)

private lemma kRaw_bounds {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    0 ≤ kRaw b x ∧ kRaw b x ≤ x := by
  have hr : 1 ≤ x / b := (one_le_div hb).mpr hx
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)) hb.le
  rw [mul_sub,mul_div_cancel₀ _ hb.ne',mul_one] at he
  unfold kRaw
  exact ⟨sub_nonneg.mpr he,sub_le_self _ (mul_nonneg hb.le (Real.log_nonneg hr)) |>.trans
    (sub_le_self _ hb.le)⟩

lemma kernel_nonneg (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : 0 ≤ kernel n x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  unfold kernel
  split
  · exact (kRaw_bounds hn' (by assumption)).1
  · exact le_rfl

private lemma kRaw_self {b : ℝ} (hb : 0 < b) : kRaw b b = 0 := by
  simp [kRaw,div_self hb.ne']

private lemma kRaw_deriv {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (kRaw b) (1 - b / x) x := by
  have hid := hasDerivAt_id' x
  have he := ((hid.div_const b).log (show x / b ≠ 0 by positivity)).const_mul b
  convert (hid.sub_const b).sub he using 1
  · rfl
  · field_simp

private lemma kInt_bound (z : ℂ) {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    ‖(x:ℂ)^z * (kRaw b x:ℂ)‖ ≤ x^(z.re + 1) := by
  have hx' := hb.trans_le hx
  obtain ⟨h0,h1⟩ := kRaw_bounds hb hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.norm_real,
    Real.norm_of_nonneg h0,Real.rpow_add_one hx'.ne']
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma kInt_integrable (s : ℂ) (hs : 2 < s.re) (b : ℝ) (hb : 0 < b) :
    IntegrableOn (kIntegrand s b) (Ioi b) := by
  have hr : (-s-1).re + 1 < -1 := by
    rw [Complex.sub_re,Complex.neg_re,Complex.one_re]
    linarith
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt hr hb) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    have hp := hb.trans hx
    exact ((Complex.continuousAt_ofReal_cpow_const x (-s-1) (Or.inr hp.ne')).mul
      (kRaw_deriv hb hp).ofReal_comp.continuousAt).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact kInt_bound _ hb (le_of_lt hx)

private lemma kInt_top (s : ℂ) (hs : 2 < s.re) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (x : ℂ)^(-s) * (kRaw b x:ℂ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ ((-s).re + 1)) atTop (𝓝 0) := by
    rw [Complex.neg_re,show -s.re + 1 = -(s.re-1) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop b] with x hx
  exact kInt_bound _ hb hx

private lemma kInt_deriv (s : ℂ) (hs : s ≠ 0) {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^(-s) * (kRaw b t:ℂ))
      ((-s) * kIntegrand s b x + ((x:ℂ)^(-s) - (b:ℂ) * (x:ℂ)^(-s-1))) x := by
  have hp := hb.trans_le hx
  have h := (hasDerivAt_ofReal_cpow_const hp.ne' (neg_ne_zero.mpr hs)).mul
    (kRaw_deriv hb hp).ofReal_comp
  convert h using 1
  · unfold kIntegrand
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
      Complex.cpow_sub _ _ (show (x:ℂ) ≠ 0 by exact_mod_cast hp.ne'),Complex.cpow_one]
    ring

private lemma kInt_eval (s : ℂ) (hs : 2 < s.re) (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ in Ioi b, kIntegrand s b x) = (b:ℂ) / (b:ℂ)^s / (s^2*(s-1)) := by
  have hs0 : s ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; linarith
  have hs1 : s-1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h,Complex.one_re] at hs; linarith
  have hp : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have hq : (-s-1).re < -1 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have h0 := (kInt_integrable s hs b hb).const_mul (-s)
  have h1 := integrableOn_Ioi_cpow_of_lt hp hb
  have h2 := (integrableOn_Ioi_cpow_of_lt hq hb).const_mul (b:ℂ)
  have h3 : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s) - (b:ℂ) * (x:ℂ)^(-s-1)) (Ioi b) :=
    h1.sub h2
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun x : ℝ => (-s)*kIntegrand s b x + ((x:ℂ)^(-s) - (b:ℂ) * (x:ℂ)^(-s-1)))
    (fun x hx => kInt_deriv s hs0 hb hx) (h0.add h3) (kInt_top s hs b hb)
  rw [integral_add h0 h3,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_Ioi_cpow_of_lt hp hb,integral_Ioi_cpow_of_lt hq hb,kRaw_self hb,
    Complex.ofReal_zero,mul_zero,sub_zero,sub_add_cancel] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr hs0)
  rw [eq_neg_of_add_eq_zero_left ht]
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpw : (b:ℂ)^s ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hs0).mpr hb'
  rw [Complex.cpow_add _ _ hb',Complex.cpow_one,Complex.cpow_neg,
    show -s+1 = -(s-1) by ring]
  field_simp
  ring

theorem kernel_mellin (s : ℂ) (hs : 2 < s.re) (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * (kernel n x:ℂ)) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s-1) * (kernel n x:ℂ)) = (n:ℂ) / (n:ℂ)^s / (s^2*(s-1)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have he : (fun x : ℝ => (x:ℂ)^(-s-1) * (kernel n x:ℂ)) =
      (Ioi (n:ℝ)).indicator (kIntegrand s n) := by
    funext x
    rcases lt_trichotomy x (n:ℝ) with h|h|h
    · rw [indicator_of_notMem (show x ∉ Ioi (n:ℝ) from not_lt.mpr h.le)]
      simp [kernel,not_le.mpr h]
    · subst x
      simp [kernel,div_self hn0.ne']
    · rw [indicator_of_mem (show x ∈ Ioi (n:ℝ) from h)]
      simp [kernel,h.le,kIntegrand,kRaw]
  constructor
  · rw [he]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (kInt_integrable s hs n hn0)).integrableOn
  · change (∫ x : ℝ in Ioi 1, (fun t : ℝ => (t:ℂ)^(-s-1) * (kernel n t:ℂ)) x) = _
    rw [he,setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
      (Ioi_subset_Ioi hn1),kInt_eval s hs n hn0,Complex.ofReal_natCast]
end PV
end

noncomputable section
namespace PV
open MeasureTheory Set
open scoped Classical
namespace CS

def term (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (n.totient : ℂ) / (n : ℂ) * ((x : ℂ)^(-s-1) * (kernel n x : ℂ))

lemma point (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, term s n x = (x:ℂ)^(-s-1) * (cost x:ℂ) := by
  have hz (n : ℕ) (hn : n ∉ Finset.Icc 1 ⌊x⌋₊) : term s n x = 0 := by
    rcases eq_or_ne n 0 with rfl | hp
    · simp [term]
    have h : ¬ (n:ℝ) ≤ x := fun hh =>
      hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp,(Nat.le_floor_iff hx).mpr hh⟩)
    simp [term,kernel,h]
  rw [tsum_eq_sum hz,cost,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [term,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma each (s : ℂ) (hs : 2 < s.re) (n : ℕ) :
    IntegrableOn (term s n) (Ioi 1) ∧
      (∫ x : ℝ in Ioi 1, term s n x) =
        (n.totient:ℂ) / (n:ℂ)^s / (s^2*(s-1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · unfold term
    simp [IntegrableOn]
  obtain ⟨hi, he⟩ := kernel_mellin s hs n (Nat.pos_of_ne_zero hn)
  refine ⟨hi.const_mul _, ?_⟩
  unfold term
  rw [integral_const_mul,he,← mul_div_assoc,← mul_div_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

lemma real_term (s : ℂ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    term (s.re:ℂ) n x = (‖term s n x‖ : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  have hkn := kernel_nonneg n (Nat.pos_of_ne_zero hn) x
  rw [term,term,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_real,Real.norm_of_nonneg hkn,
    Complex.sub_re,Complex.neg_re,Complex.one_re]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_cpow hx.le,
    Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast]

lemma norms (s : ℂ) (hs : 2 < s.re) :
    Summable (fun n : ℕ => ∫ x : ℝ in Ioi 1, ‖term s n x‖) := by
  let w : ℂ := s.re
  have hw : 2 < w.re := hs
  have h := ((phi_series w hw).div_const (w^2*(w-1))).summable.norm
  refine h.congr ?_
  intro n
  have he : (∫ x : ℝ in Ioi 1, term w n x) =
      ∫ x : ℝ in Ioi 1, (‖term s n x‖ : ℂ) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun x hx => real_term s n x (lt_trans zero_lt_one hx))
  rw [← (each w hw n).2,he,integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

end CS

open CS in
theorem cost_mellin (s : ℂ) (hs : 2 < s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * (cost x:ℂ)) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s-1) * (cost x:ℂ)) =
      riemannZeta (s-1) / riemannZeta s / (s^2*(s-1)) := by
  have h : (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s-1) * (cost x:ℂ)) =
      riemannZeta (s-1) / riemannZeta s / (s^2*(s-1)) := by
    calc
      _ = ∫ x : ℝ in Ioi 1, ∑' n : ℕ, term s n x :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
          (point s x (le_trans zero_le_one (le_of_lt hx))).symm)
      _ = ∑' n : ℕ, ∫ x : ℝ in Ioi 1, term s n x :=
        (integral_tsum_of_summable_integral_norm
          (fun n => (each s hs n).1)
          (norms s hs)).symm
      _ = _ := (tsum_congr fun n => (each s hs n).2).trans
        ((phi_series s hs).div_const (s^2*(s-1))).tsum_eq
  refine ⟨?_, h⟩
  -- The evaluated integral is nonzero, which also certifies integrability.
  by_contra bad
  have h0 : s ≠ 0 := by intro he; rw [he,Complex.zero_re] at hs; linarith
  have h1 : s ≠ 1 := by intro he; rw [he,Complex.one_re] at hs; linarith
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hz' : riemannZeta (s-1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.sub_re,Complex.one_re]; linarith)
  have hn := div_ne_zero (div_ne_zero hz' hz) (mul_ne_zero (pow_ne_zero 2 h0) (sub_ne_zero.mpr h1))
  exact hn (h.symm.trans (integral_undef bad))

end PV
end

/- Adapted from gfhdhytghd, Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation
   (LandauMellin, LandauTaylor, LandauBoundary, cdbb77458).
   We use the ray (1,∞), negative logarithmic moments, and measurability
   deduced from a single convergent Mellin integral, without assuming continuity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PV.Land

def ker (f : ℝ → ℝ) (z : ℂ) (t : ℝ) := (t : ℂ) ^ (-z - 1) * (f t : ℂ)
def mell01 (f : ℝ → ℝ) (z : ℂ) := ∫ t in Ioi (1 : ℝ), ker f z t
def good01 (f : ℝ → ℝ) (z : ℂ) := IntegrableOn (ker f z) (Ioi 1)
def Meas (f : ℝ → ℝ) : Prop :=
  ∀ z : ℂ, AEStronglyMeasurable (ker f z) (volume.restrict (Ioi 1))

theorem meas_of_good {f : ℝ → ℝ} {w : ℂ} (hw : good01 f w) : Meas f := by
  intro z
  have hm : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (w - z)) (Ioi 1) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (lt_trans zero_lt_one ht).ne')
  refine ((hm.aestronglyMeasurable measurableSet_Ioi).mul hw.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
  change (t:ℂ)^(w-z) * ker f w t = ker f z t
  rw [ker,ker,← mul_assoc,← Complex.cpow_add _ _ h0,show w-z+(-w-1) = -z-1 by ring]

theorem norm_ker (f : ℝ → ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖ker f z t‖ = t ^ (-z.re - 1) * |f t| := by
  rw [ker, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.norm_real, Real.norm_eq_abs]

theorem norm_ker_mono (f : ℝ → ℝ) {z w : ℂ} (h : z.re ≤ w.re)
    {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) : ‖ker f w t‖ ≤ ‖ker f z t‖ := by
  rw [norm_ker f w (lt_trans zero_lt_one ht), norm_ker f z (lt_trans zero_lt_one ht)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (sub_le_sub_right (neg_le_neg h) 1)) (abs_nonneg _)

theorem good_mono {f : ℝ → ℝ} (hf : Meas f) {z w : ℂ}
    (hg : good01 f z) (h : z.re ≤ w.re) : good01 f w := by
  exact Integrable.mono hg (hf w)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_ker_mono f h ht)

theorem cont_log_mul {f : ℝ → ℝ} (hf : Meas f) :
    Meas (fun t ↦ -Real.log t * f t) := by
  intro z
  have hm : ContinuousOn (fun t : ℝ => ((-Real.log t : ℝ) : ℂ)) (Ioi 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono (fun _ ht ↦ (lt_trans zero_lt_one ht).ne')).neg
  refine ((hm.aestronglyMeasurable measurableSet_Ioi).mul (hf z)).congr ?_
  filter_upwards with t
  change ((-Real.log t : ℝ) : ℂ) * ker f z t = ker _ z t
  simp only [ker,Complex.ofReal_mul]
  ring

theorem good_log_mul {f : ℝ → ℝ} (hf : Meas f) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (z : ℂ) (hz : a < z.re) :
    good01 (fun t ↦ -Real.log t * f t) z := by
  obtain ⟨b,hb,hbz⟩ := exists_between hz
  have hb' : Integrable (ker f (b : ℂ)) (volume.restrict (Ioi 1)) := hg b hb
  change Integrable (ker (fun t ↦ -Real.log t * f t) z) (volume.restrict (Ioi 1))
  refine (hb'.norm.const_mul (z.re - b)⁻¹).mono' (cont_log_mul hf z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_ker _ _ (lt_trans zero_lt_one ht), norm_ker _ _ (lt_trans zero_lt_one ht), Complex.ofReal_re, abs_mul, abs_neg]
  have hlog : |Real.log t| ≤ (z.re - b)⁻¹ * t ^ (z.re - b) := by
    rw [abs_of_nonneg (Real.log_nonneg (le_of_lt ht)),
      Real.rpow_def_of_pos (lt_trans zero_lt_one ht), le_inv_mul_iff₀ (sub_pos.mpr hbz)]
    linarith [Real.add_one_le_exp (Real.log t * (z.re - b))]
  calc
    _ ≤ t ^ (-z.re - 1) * (((z.re - b)⁻¹ * t ^ (z.re - b)) * |f t|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
        (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) _).le
    _ = (z.re - b)⁻¹ * ((t ^ (-z.re - 1) * t ^ (z.re - b)) * |f t|) := by ring
    _ = _ := by rw [← Real.rpow_add (lt_trans zero_lt_one ht), show -z.re - 1 + (z.re - b) = -b - 1 by ring]

theorem hasDeriv_mell01 {f : ℝ → ℝ} (hf : Meas f) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) {z : ℂ} (hz : a < z.re) :
    HasDerivAt (mell01 f) (mell01 (fun t ↦ -Real.log t * f t) z) z := by
  obtain ⟨b,hb,hbz⟩ := exists_between hz
  let g (t : ℝ) := -Real.log t * f t
  have hi : Integrable (ker g (b : ℂ)) (volume.restrict (Ioi 1)) := good_log_mul hf hg b hb
  have hnh : {w : ℂ | b < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbz
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      ∀ w ∈ {w : ℂ | b < w.re}, HasDerivAt (fun s ↦ ker f s t) (ker g w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w _
    have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
    unfold ker g
    convert (((hasDerivAt_id' w).neg.sub_const 1).const_cpow (Or.inl h0)).mul_const (f t : ℂ)
      using 1
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_log (lt_trans zero_lt_one ht).le]
    simp only [Pi.neg_apply]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := ker f) (F' := ker g)
    hnh (Eventually.of_forall (hf)) (hg z hz) (cont_log_mul hf z)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht _ hw ↦
      norm_ker_mono g (show (b : ℂ).re ≤ _ from le_of_lt hw) ht) hi.norm hd).2

def moment (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := (-Real.log t) ^ n * f t

theorem moment_zero (f : ℝ → ℝ) : moment f 0 = f := by
  funext t
  simp [moment]

theorem moment_succ (f : ℝ → ℝ) (n : ℕ) :
    moment f (n + 1) = (fun t ↦ -Real.log t * moment f n t) := by
  funext t
  rw [moment, moment, pow_succ']
  ring

theorem cont_moment {f : ℝ → ℝ} (hf : Meas f) (n : ℕ) :
    Meas (moment f n) := by
  induction n with
  | zero => simpa only [moment_zero] using hf
  | succ n ih =>
    rw [moment_succ]
    exact cont_log_mul ih

theorem good_moment {f : ℝ → ℝ} (hf : Meas f) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (n : ℕ) :
    ∀ z : ℂ, a < z.re → good01 (moment f n) z := by
  induction n with
  | zero => simpa [moment_zero] using hg
  | succ n ih =>
    rw [moment_succ]
    exact good_log_mul (cont_moment hf n) ih

theorem iterated_mell01 {f : ℝ → ℝ} (hf : Meas f) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (n : ℕ) {z : ℂ} (hz : a < z.re) :
    iteratedDeriv n (mell01 f) z = mell01 (moment f n) z := by
  induction n generalizing z with
  | zero => simp [moment_zero]
  | succ n ih =>
    have heq : iteratedDeriv n (mell01 f) =ᶠ[𝓝 z] mell01 (moment f n) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz]
        with w hw using ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq, moment_succ]
    exact (hasDeriv_mell01 (cont_moment hf n) (good_moment hf hg n) hz).deriv



theorem analyticAt_mell01 {f : ℝ → ℝ} (hf : Meas f)
    {a : ℝ} (hg : ∀ z : ℂ, a < z.re → good01 f z) {z : ℂ} (hz : a < z.re) :
    AnalyticAt ℂ (mell01 f) z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | a < w.re})
  · exact fun _ hw ↦ (hasDeriv_mell01 hf hg hw).differentiableAt.differentiableWithinAt
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

private theorem integrable_of_pos_series {μ : Measure ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ n, Integrable (G n) μ) (hpos : ∀ᵐ t ∂μ, ∀ n, 0 ≤ G n t)
    (hs : Summable (fun n ↦ ∫ t, G n t ∂μ)) (hg : AEStronglyMeasurable g μ)
    (he : ∀ᵐ t ∂μ, HasSum (fun n ↦ G n t) (g t)) : Integrable g μ := by
  have hp (n : ℕ) : 0 ≤ᵐ[μ] G n := hpos.mono fun _ ht ↦ ht n
  have hn : ∀ n, 0 ≤ ∫ t, G n t ∂μ := fun n ↦ integral_nonneg_of_ae (hp n)
  refine ⟨hg,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  calc
    _ = ∫⁻ t, ∑' n, ENNReal.ofReal (G n t) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos, he] with t ht h
      rw [← h.tsum_eq, Real.norm_of_nonneg (tsum_nonneg ht),
        ENNReal.ofReal_tsum_of_nonneg ht h.summable]
    _ = ∑' n, ∫⁻ t, ENNReal.ofReal (G n t) ∂μ :=
      lintegral_tsum (fun n ↦ (hG n).aemeasurable.ennreal_ofReal)
    _ = ENNReal.ofReal (∑' n, ∫ t, G n t ∂μ) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
      exact tsum_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hG n) (hp n)).symm
    _ < ∞ := ENNReal.ofReal_lt_top

def realKer (f : ℝ → ℝ) (x t : ℝ) := t ^ (-x - 1) * f t

theorem ker_real (f : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ker f (x : ℂ) t = (realKer f x t : ℂ) := by
  rw [ker, realKer, Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_one]

theorem good_real_iff (f : ℝ → ℝ) (x : ℝ) :
    good01 f (x : ℂ) ↔ IntegrableOn (realKer f x) (Ioi 1) := by
  constructor
  · intro h
    refine (Integrable.re h).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (ker f x t).re = realKer f x t
    rw [ker_real _ _ (lt_trans zero_lt_one ht), Complex.ofReal_re]
  · intro h
    refine (Integrable.ofReal (𝕜 := ℂ) h).congr ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ (ker_real f x (lt_trans zero_lt_one ht)).symm

private def term (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) (t : ℝ) :=
  ((y - x) * (-Real.log t)) ^ n / n.factorial * realKer f x t

private theorem term_nonneg {f : ℝ → ℝ} (hp : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t)
    {x y : ℝ} (hy : y ≤ x) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) (n : ℕ) :
    0 ≤ term f x y n t :=
  mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy)
    (neg_nonpos.mpr (Real.log_nonneg (le_of_lt ht)))) n) (Nat.cast_nonneg _))
    (mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) _).le (hp t ht))

private theorem term_sum (f : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ term f x y n t) (realKer f y t) := by
  have h : HasSum (fun n : ℕ ↦ ((y - x) * (-Real.log t)) ^ n / n.factorial)
      (Real.exp ((y - x) * (-Real.log t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : Real.exp ((y - x) * (-Real.log t)) * realKer f x t = realKer f y t := by
    rw [show (y-x)*(-Real.log t) = Real.log t * (x-y) by ring, ← Real.rpow_def_of_pos ht, realKer, realKer,
      ← mul_assoc, ← Real.rpow_add ht, show x - y + (-x - 1) = -y - 1 by ring]
  rw [← he]
  exact h.mul_right _

private theorem term_as_moment (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (term f x y n t : ℂ) =
      ((n.factorial : ℂ)⁻¹ * ((y : ℂ) - (x : ℂ)) ^ n) * ker (moment f n) (x : ℂ) t := by
  rw [ker_real _ _ ht]
  unfold term realKer moment
  push_cast
  rw [mul_pow]
  ring

private theorem term_integrable {f : ℝ → ℝ} {x : ℝ} (y : ℝ) (n : ℕ)
    (h : good01 (moment f n) (x : ℂ)) : IntegrableOn (term f x y n) (Ioi 1) := by
  let c : ℂ := (n.factorial : ℂ)⁻¹ * ((y : ℂ) - (x : ℂ)) ^ n
  refine ((Integrable.const_mul h c).re).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (c * ker (moment f n) x t).re = term f x y n t
  rw [show c * ker (moment f n) x t = (term f x y n t : ℂ) from
    (term_as_moment f x y n (lt_trans zero_lt_one ht)).symm, Complex.ofReal_re]

private theorem term_integral (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) :
    Complex.ofReal (∫ t in Ioi (1 : ℝ), term f x y n t) =
      (n.factorial : ℂ)⁻¹ • ((y : ℂ) - (x : ℂ)) ^ n • mell01 (moment f n) x := by
  rw [← integral_complex_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, mell01,
    ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    term_as_moment f x y n (lt_trans zero_lt_one ht))

theorem good_left_of_analytic {f : ℝ → ℝ} (hf : Meas f)
    (hp : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) {x y r : ℝ} (hx : a < x) (hy : y ≤ x)
    {F : ℂ → ℂ} (heq : F =ᶠ[𝓝 (x : ℂ)] mell01 f)
    (hd : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hball : (y : ℂ) ∈ Metric.ball (x : ℂ) r) :
    good01 f (y : ℂ) := by
  have hs : Summable (fun n ↦ ∫ t in Ioi (1 : ℝ), term f x y n t) := by
    refine (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hd hball)).summable.congr ?_
    intro n
    rw [heq.iteratedDeriv_eq n, iterated_mell01 hf hg n hx, ← term_integral]
    exact Complex.ofReal_re _
  rw [good_real_iff]
  refine integrable_of_pos_series
    (fun n ↦ term_integrable y n (good_moment hf hg n x hx))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ term_nonneg hp hy ht)
    hs ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ term_sum f x y (lt_trans zero_lt_one ht))
  refine (hf y).re.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (ker f (y : ℂ) t).re = realKer f y t
  rw [ker_real _ _ (lt_trans zero_lt_one ht), Complex.ofReal_re]

/-- Identify two analytic germs along a connected real ray. -/
private theorem germ_real {f : ℝ → ℝ} (hf : Meas f) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z)
    {F : ℂ → ℂ} (hF : ∀ x : ℝ, a < x → AnalyticAt ℂ F (x : ℂ))
    (heq : ∀ z : ℂ, 2 < z.re → F z = mell01 f z)
    {x : ℝ} (hx : a < x) : F =ᶠ[𝓝 (x : ℂ)] mell01 f := by
  have hnear' : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), a < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
  have hnear := hnear'.and (hF x hx).eventually_analyticAt
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hnear
  let ray := Complex.ofReal '' Ioi a
  let S := ray ∪ Metric.ball (x : ℂ) r
  have hpre : IsPreconnected S :=
    IsPreconnected.union (x : ℂ) (show (x : ℂ) ∈ ray from ⟨x,hx,rfl⟩)
      (Metric.mem_ball_self hr) (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn)
      (convex_ball _ _).isPreconnected
  have hpair : ∀ w ∈ S, a < w.re ∧ AnalyticAt ℂ F w := by
    rintro w (⟨v,hv,rfl⟩ | hw)
    · exact ⟨hv,hF v hv⟩
    · exact hr' hw
  have hF' : AnalyticOnNhd ℂ F S := fun w hw ↦ (hpair w hw).2
  have hM : AnalyticOnNhd ℂ (mell01 f) S :=
    fun w hw ↦ analyticAt_mell01 hf hg (hpair w hw).1
  obtain ⟨b,hb⟩ := exists_gt (max a 2)
  have hbase : (b : ℂ) ∈ S := Or.inl ⟨b, (max_lt_iff.mp hb).1, rfl⟩
  have hstart : F =ᶠ[𝓝 (b : ℂ)] mell01 f := by
    have hb' : 2 < (b : ℂ).re := (max_lt_iff.mp hb).2
    have hnb : ∀ᶠ w : ℂ in 𝓝 (b : ℂ), 2 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb'
    filter_upwards [hnb] with w hw using heq w hw
  have hvalid : EqOn F (mell01 f) S :=
    hF'.eqOn_of_preconnected_of_eventuallyEq hM hpre hbase hstart
  filter_upwards [Metric.ball_mem_nhds (x : ℂ) hr] with w hw using hvalid (Or.inr hw)

/-- Landau's theorem for a nonnegative Mellin integrand supported in `(1,∞)`. -/
theorem good_nonneg {f : ℝ → ℝ} (hf : Meas f)
    (hp : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t) {F : ℂ → ℂ}
    (hF : ∀ x : ℝ, 0 < x → AnalyticAt ℂ F (x : ℂ))
    (hg : ∀ z : ℂ, 2 < z.re → good01 f z)
    (heq : ∀ z : ℂ, 2 < z.re → F z = mell01 f z)
    {z : ℂ} (hz : 0 < z.re) : good01 f z := by
  by_contra hbad
  let S := {a : ℝ | ∀ w : ℂ, a < w.re → good01 f w}
  have hne : S.Nonempty := ⟨2,hg⟩
  have hl : z.re ∈ lowerBounds S := fun _ ha ↦ le_of_not_gt fun h ↦ hbad (ha z h)
  let a := sInf S
  have ha : 0 < a := hz.trans_le (le_csInf hne hl)
  have hga : ∀ w : ℂ, a < w.re → good01 f w := by
    intro w hw
    obtain ⟨b,hb,hbw⟩ := exists_lt_of_csInf_lt hne hw
    exact hb w hbw
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hF a ha).eventually_analyticAt
  let x := a + r / 4
  let y := a - r / 4
  have hx : a < x := by unfold x; linarith
  have hy : y < a := by unfold y; linarith
  have hcx : dist (x : ℂ) (a : ℂ) = r / 4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hx)]
    unfold x
    ring
  have hd : DifferentiableOn ℂ F (Metric.ball (x : ℂ) (3 * r / 4)) := by
    intro w hw
    have hw' : w ∈ Metric.ball (a : ℂ) r := by
      rw [Metric.mem_ball] at hw ⊢
      linarith [dist_triangle w (x : ℂ) (a : ℂ)]
    exact (show AnalyticAt ℂ F w from hr' hw').differentiableAt.differentiableWithinAt
  have hball : (y : ℂ) ∈ Metric.ball (x : ℂ) (3 * r / 4) := by
    rw [mem_ball_iff_norm', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hy.trans hx))]
    unfold x y
    linarith
  have hx' := germ_real hf hga (fun v hv ↦ hF v (ha.trans hv)) heq hx
  have hgy := good_left_of_analytic hf hp hga hx (hy.trans hx).le hx' hd hball
  have hys : y ∈ S := fun _ hw ↦ good_mono hf hgy (le_of_lt hw)
  exact hy.not_ge (csInf_le (show BddBelow S from ⟨z.re,hl⟩) hys)

end PV.Land
end

noncomputable section
open Set Filter
open scoped Topology
namespace PV
namespace Land
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach
open Explicit

/- The entire regularization and the lower bound on the real axis are
   from Conjectures.Goldbach.ZetaZeroCountExplicit. -/
lemma reg_real {x : ℝ} (hx : 0 < x) : zetaF (x : ℂ) ≠ 0 := by
  rcases lt_trichotomy x 1 with h | h | h
  · have hp := hx.trans_le (RSBounds.BacklundCountIdentity.re_zetaF_real_ge hx h)
    intro hz
    rw [hz,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · simp [h,zetaF]
  · have h1 : (x : ℂ) ≠ 1 := mt Complex.ofReal_eq_one.mp h.ne'
    rw [zetaF_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_lt_re h)

def base (z : ℂ) : ℂ := zetaF z * z^2
def num (z : ℂ) : ℂ := (1/(4*riemannZeta 2)) * base z - zetaF (z-1)
def model (z : ℂ) := dslope num 2 z / base z

lemma base_an (z : ℂ) : AnalyticAt ℂ base z :=
  (differentiable_zetaF.analyticAt z).mul (analyticAt_id.pow 2)

lemma num_an (z : ℂ) : AnalyticAt ℂ num z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => w - 1) z := analyticAt_id.sub analyticAt_const
  exact (analyticAt_const.mul (base_an z)).sub
    ((differentiable_zetaF.analyticAt (z-1)).comp (f := fun w : ℂ => w - 1) ha)

lemma model_an (x : ℝ) (hx : 0 < x) : AnalyticAt ℂ model (x : ℂ) := by
  have hb : base (x : ℂ) ≠ 0 :=
    mul_ne_zero (reg_real hx) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact ((num_an _).dslope 2).div (base_an _) hb

lemma num_two : num 2 = 0 := by
  have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have h1 : zetaF 1 = 1 := by simp [zetaF]
  rw [num,base, zetaF_of_ne (show (2:ℂ) ≠ 1 by norm_num),
    show (2:ℂ)-1=1 by norm_num,h1]
  field_simp
  ring

lemma law_num {E : ℝ → ℝ} (hm : MellinLaw E) (z : ℂ) (hz : 2 < z.re) :
    num z = (z-2) * base z * mell01 E z := by
  have h0 : z ≠ 0 := by intro he; rw [he,Complex.zero_re] at hz; linarith
  have h1 : z ≠ 1 := by intro he; rw [he,Complex.one_re] at hz; linarith
  have h2 : z ≠ 2 := by intro he; rw [he] at hz; norm_num at hz
  have h3 : z-1 ≠ 1 := by
    intro he
    apply h2
    linear_combination he
  have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have he : mell01 E z = (1/(4*riemannZeta 2))/(z-2) -
      riemannZeta (z-1) / riemannZeta z / (z^2*(z-1)) := (hm z hz).2
  rw [he,num,base,zetaF_of_ne h1,zetaF_of_ne h3]
  have hζ2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2]
  ring

lemma law_model {E : ℝ → ℝ} (hm : MellinLaw E) (z : ℂ) (hz : 2 < z.re) :
    model z = mell01 E z := by
  have h0 : z ≠ 0 := by intro he; rw [he,Complex.zero_re] at hz; linarith
  have h1 : z ≠ 1 := by intro he; rw [he,Complex.one_re] at hz; linarith
  have h2 : z ≠ 2 := by intro he; rw [he] at hz; norm_num at hz
  have hb : base z ≠ 0 := by
    rw [base,zetaF_of_ne h1]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1)
      (riemannZeta_ne_zero_of_one_lt_re (by linarith))) (pow_ne_zero _ h0)
  rw [model,dslope_of_ne _ h2,slope_def_field,num_two,sub_zero,law_num hm z hz]
  field_simp [sub_ne_zero.mpr h2]

lemma extended_num {E : ℝ → ℝ} (hE : ∀ x : ℝ, 1 ≤ x → 0 ≤ E x)
    (hm : MellinLaw E) {z : ℂ} (hz : 0 < z.re) :
    num z = (z-2) * base z * mell01 E z := by
  have hg : ∀ w : ℂ, 2 < w.re → good01 E w := fun w hw => (hm w hw).1
  have hmeas := meas_of_good (hg 3 (by norm_num))
  have hall : ∀ w : ℂ, 0 < w.re → good01 E w :=
    fun _ hw => good_nonneg hmeas (fun t ht => hE t (le_of_lt ht)) model_an hg (law_model hm) hw
  let S := {w : ℂ | 0 < w.re}
  have hpre : IsPreconnected S :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hn : AnalyticOnNhd ℂ num S := fun w _ => num_an w
  have hr : AnalyticOnNhd ℂ (fun w : ℂ => (w-2) * base w * mell01 E w) S := by
    intro w hw
    exact ((analyticAt_id.sub analyticAt_const).mul (base_an w)).mul
      (analyticAt_mell01 hmeas hall hw)
  have h3 : (3 : ℂ) ∈ S := by simp [S]
  have he : num =ᶠ[𝓝 (3 : ℂ)] (fun w : ℂ => (w-2) * base w * mell01 E w) := by
    have hh : ∀ᶠ w : ℂ in 𝓝 (3 : ℂ), 2 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hh] with w hw using law_num hm w hw
  exact hn.eqOn_of_preconnected_of_eventuallyEq hr hpre h3 he hz

end Land

open Land
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.Explicit

theorem contradiction_law (hz : ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0)
    (E : ℝ → ℝ) (hE : ∀ x : ℝ, 1 ≤ x → 0 ≤ E x) (hm : MellinLaw E) : False := by
  obtain ⟨s,h0,h1,hi,hs⟩ := hz
  have hn : s ≠ 1 := by intro h; rw [h,Complex.one_re] at h1; exact lt_irrefl _ h1
  have hn' : s-1 ≠ 1 := by
    intro h
    have ht := congrArg Complex.im h
    simp at ht
    exact hi.ne' ht
  have he := extended_num hE hm h0
  rw [num,base,zetaF_of_ne hn,hs] at he
  have hz' : zetaF (s-1) = 0 := by simpa using he
  rw [zetaF_of_ne hn'] at hz'
  have hρ : riemannZeta (s-1) = 0 :=
    (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hn')
  have hre : (s-1).re ≤ 0 := by rw [Complex.sub_re,Complex.one_re]; exact sub_nonpos.mpr h1.le
  obtain ⟨n,hnn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre).mp hρ
  have ht := congrArg Complex.im hnn
  norm_num at ht
  exact hi.ne' ht

end PV
end

namespace PV

theorem has_zero :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0 := by
  obtain ⟨Z, hZ, hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit 1000 (by norm_num)
  have hne : Z.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, Nat.cast_zero] at hb
    have hlog : Real.log 1000 ≤ 10 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1000)
        (by norm_num : (1000 : ℝ) ≤ 2 ^ (10:ℕ))
      rw [Real.log_pow] at h
      norm_num at h
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hT : 100 ≤ 1000 / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      linarith [Real.pi_lt_four]
    have hmain : 1 ≤ Real.log (1000 / (2 * Real.pi * Real.exp 1)) := by
      rw [← div_div, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (Real.exp_pos _)]
      exact (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le).trans
        ((by norm_num : (3:ℝ)*3 ≤ 100).trans hT)
    have hmul := mul_le_mul hT hmain (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    linarith [(abs_le.mp hb).1]
  obtain ⟨s, hs⟩ := hne
  obtain ⟨h0, h1, hi, _, hz⟩ := (hZ s).mp hs
  exact ⟨s, h0, h1, hi, hz⟩

end PV

noncomputable section
namespace PV
open MeasureTheory Set

theorem resid_mellin : MellinLaw resid := by
  intro s hs
  let c : ℂ := 1/(4*riemannZeta 2)
  have hc : c = ((3 / (2 * Real.pi^2) : ℝ) : ℂ) := by
    unfold c
    rw [riemannZeta_two]
    push_cast
    ring
  have hcc : (1-s).re < -1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hI := (integrableOn_Ioi_cpow_of_lt hcc (by norm_num : (0:ℝ) < 1)).const_mul c
  obtain ⟨hJ, hsum⟩ := cost_mellin s hs
  have hpoint : EqOn (fun x : ℝ => (x:ℂ)^(-s-1) * (resid x:ℂ))
      (fun x : ℝ => c * (x:ℂ)^(1-s) - (x:ℂ)^(-s-1) * (cost x:ℂ)) (Ioi 1) := by
    intro x hx
    have hxp : 0 < x := lt_trans zero_lt_one hx
    dsimp only [resid]
    rw [hc, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      show (1-s:ℂ) = -s-1 + 2 by ring, Complex.cpow_add _ _ (by exact_mod_cast hxp.ne' : (x:ℂ) ≠ 0),
      Complex.cpow_two]
    ring
  refine ⟨IntegrableOn.congr_fun (hI.sub hJ) hpoint.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_sub hI hJ,
    hsum, integral_const_mul, integral_Ioi_cpow_of_lt hcc (by norm_num : (0:ℝ)<1),
    Complex.ofReal_one, Complex.one_cpow]
  rw [show (1-s+1:ℂ) = -(s-2) by ring]
  rw [neg_div_neg_eq, mul_one_div]

theorem impossible : ¬ Target := by
  intro h
  exact contradiction_law has_zero resid (resid_nonneg (angle_law ray_law poly_law) h) resid_mellin
end PV
end

theorem Conjectures.Cuts.Refutec4d20cefbb2519fd9a8943af : ¬ (open scoped Classical in
let grid := fun H : ℕ => (Finset.Icc 2 H).biUnion fun d =>
 ((Finset.Ico 1 d).image fun a : ℕ => (a:ℝ)/(d:ℝ))
let ok := fun H D : ℕ =>
 ∃ w : ℕ → ℝ, (∀ k ≤ D, 0 ≤ w k) ∧
 let W := fun t : ℝ => w 0 + 2*∑ k ∈ Finset.Icc 1 D, w k * Real.cos (2*Real.pi*k*t)
 W 0 = 1 ∧ (∀ t, 0 ≤ W t) ∧ ∀ t ∈ grid H, W t = 0
∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 2 ≤ h ∧ ∀ H : ℕ, h ≤ H →
 ∃ D : ℕ, ok H D ∧ (∀ j < D, ¬ ok H j) ∧ |(D:ℝ)/(grid H).card - 1| < ε) := by
  exact PV.impossible
