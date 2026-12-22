import Conjectures.Goldbach.ZwsAllSpectral.Seed
import Conjectures.Goldbach.ZwsAll.BetaSharp
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAll.Batch24
import Mathlib
import Main
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch28

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatSide -/
section
noncomputable section
namespace ChenLoghat
open Real MeasureTheory SmoothingLimit Set Filter
open scoped Topology
def side (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..a, (1 - (t:ℂ)/a) * Complex.exp (z*t)
lemma ac_ne : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a_pos.ne'
lemma side_formula {z : ℂ} (hz : z ≠ 0) :
    side z = (Complex.exp (z*a) - 1 - z*a) / (a*z^2) := by
  let F : ℂ → ℂ := fun t => (1 + (a-t)*z) * Complex.exp (z*t) / (a*z^2)
  have hD (x : ℂ) : HasDerivAt F ((1 - x/a) * Complex.exp (z*x)) x := by
    have hE := (Complex.hasDerivAt_exp (z*x)).comp x (hasDerivAt_const_mul z)
    have h1 := ((((hasDerivAt_id' x).const_sub (a:ℂ)).mul_const z).const_add (1:ℂ))
    have h2 := (h1.mul hE).div_const (a*z^2)
    dsimp [Function.comp] at h2
    convert h2 using 1
    rw [eq_div_iff (mul_ne_zero ac_ne (pow_ne_zero 2 hz))]
    rw [show 1-x/a = ((a:ℂ)-x)/a by rw [sub_div,div_self ac_ne],
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff ac_ne]
    ring
  rw [side,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F (t:ℂ)) (fun x _ => (hD (x:ℂ)).comp_ofReal)
    ((by fun_prop : Continuous (fun t : ℝ => (1 - (t:ℂ)/a) * Complex.exp (z*t))).intervalIntegrable _ _)]
  simp only [F,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring
lemma side_zero : side 0 = a/2 := by
  let F : ℂ → ℂ := fun t => t-t^2/(2*a)
  have hD (x : ℂ) : HasDerivAt F (1-x/a) x := by
    have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const (2*(a:ℂ)))
    convert h using 1
    norm_num
    field_simp [ac_ne]
  simp only [side,zero_mul,Complex.exp_zero,mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F (t:ℂ)) (fun x _ => (hD (x:ℂ)).comp_ofReal)
    ((by fun_prop : Continuous (fun t : ℝ => 1 - (t:ℂ)/a)).intervalIntegrable _ _)]
  simp only [F,Complex.ofReal_zero]
  field_simp [ac_ne]
  ring
lemma side_real {x : ℝ} (hx : x ≠ 0) :
    side x = Complex.ofReal ((Real.exp (x*a)-1-x*a)/(a*x^2)) := by
  rw [side_formula (Complex.ofReal_ne_zero.mpr hx)]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub,Complex.ofReal_exp]
  push_cast
  rfl
lemma side_norm_le {z : ℂ} (hz : z.re ≤ 0) : ‖side z‖ ≤ a := by
  have ha := a_pos
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=a) (C:=1) ?_).trans
  · rw [sub_zero,abs_of_pos ha,one_mul]
  intro t ht
  rw [uIoc_of_le ha.le] at ht
  change ‖(1 - (t:ℂ)/a) * Complex.exp (z*t)‖ ≤ 1
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,
    mul_zero,sub_zero,←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr ht.2))]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (div_nonneg ht.1.le ha.le))).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz ht.1.le))
end ChenLoghat
end
end

/- LoghatLaplace -/
section
noncomputable section
namespace ChenLoghat
open Real SmoothingLimit
open scoped ComplexConjugate
variable {z : ℂ} {R : ℝ}
def rest (z : ℂ) : ℂ := (Complex.exp (z*a)-1)/(a*z^2)
def diff (R : ℝ) (z : ℂ) : ℂ := side z - side (z-R)
lemma side_split (hz : z ≠ 0) : side z = rest z - z⁻¹ := by
  rw [side_formula hz, rest, sub_div, show z*a / (a*z^2) = z⁻¹ by
    rw [div_eq_iff (mul_ne_zero ac_ne (pow_ne_zero 2 hz)), pow_two]
    calc
      z*a = (z⁻¹*z)*(z*a) := by rw [inv_mul_cancel₀ hz,one_mul]
      _ = _ := by ring]
lemma rest_bound (h : z.re ≤ 0) : ‖rest z‖ ≤ 2 / (a*‖z‖^2) := by
  have ha := a_pos
  have he : ‖Complex.exp (z*a)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg h ha.le
  rw [rest,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_pow]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) (by positivity)
lemma side_nonneg (h : z.re = 0) : 0 ≤ (side z).re := by
  by_cases hz : z = 0
  · rw [hz, side_zero, Complex.div_ofNat_re, Complex.ofReal_re]
    exact (half_pos a_pos).le
  have ha := a_pos
  have he : (Complex.exp (z*a)).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [Complex.norm_exp]
    simp [Complex.mul_re,h]
  have hsq : z^2 = -((z.im:ℂ)^2) := by
    apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,h]
  rw [side_split hz,Complex.sub_re,Complex.inv_re,h,zero_div,sub_zero,rest,hsq,
    mul_neg,div_neg_eq_neg_div,Complex.neg_re,← Complex.ofReal_pow,
    ←Complex.ofReal_mul,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity))
lemma side_neg (h : z.re = 0) : side (-z) = conj (side z) := by
  have hc : conj z = -z := by apply Complex.ext <;> simp [h]
  by_cases hz : z = 0
  · have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    simp [hz,side_zero,h2]
  rw [side_formula (neg_ne_zero.mpr hz),side_formula hz]
  simp [map_div₀,←Complex.exp_conj,hc]
lemma side_line_re_le (h : z.re = 0) (hR : 0 < R) :
    (side (z-R)).re ≤ (1+2/(a*R))*(R/(R^2+z.im^2)) := by
  have hz : (z-R).re = -R := by simp [h]
  have hne : z-(R:ℂ) ≠ 0 := fun e => by rw [e,Complex.zero_re] at hz; linarith
  have hsq : ‖z-R‖^2 = R^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hz]
    simp [sq]
  have hu := (Complex.re_le_norm (rest (z-R))).trans (rest_bound (show (z-R).re ≤ 0 by rw [hz]; linarith))
  rw [hsq] at hu
  rw [side_split hne,Complex.sub_re,Complex.inv_re,←Complex.sq_norm,hsq,hz]
  refine (sub_le_sub hu le_rfl).trans (le_of_eq ?_)
  have ha := a_pos
  field_simp
  ring
end ChenLoghat
end
end

/- LoghatDecay -/
section
noncomputable section
namespace ChenLoghat
open Real SmoothingLimit
variable {z : ℂ} {R : ℝ}
lemma shift_norm (h : z.re ≤ 0) (hR : 0 ≤ R) : ‖z‖ ≤ ‖z-R‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hR,sq_nonneg R]
lemma diff_quad (h : z.re ≤ 0) (hR : 0 < R) (hz : z ≠ 0) :
    ‖diff R z‖ ≤ (4/a+R)/‖z‖^2 := by
  have hn := norm_pos_iff.mpr hz
  have hs := shift_norm h hR.le
  have hg : z-(R:ℂ) ≠ 0 := norm_pos_iff.mp (hn.trans_le hs)
  have hd : diff R z = rest z - rest (z-R) + (R:ℂ)/(z*(z-R)) := by
    rw [diff,side_split hz,side_split hg,show (R:ℂ)/(z*(z-R)) = (z-R)⁻¹-z⁻¹ by
      rw [div_eq_iff (mul_ne_zero hz hg),sub_mul]
      rw [mul_left_comm,inv_mul_cancel₀ hg,inv_mul_cancel_left₀ hz]
      ring]
    ring
  have hb := rest_bound (show (z-R).re ≤ 0 by rw [Complex.sub_re,Complex.ofReal_re]; linarith)
  have ha := a_pos
  have hu : ‖rest (z-R)‖ ≤ 2/(a*‖z‖^2) :=
    hb.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hs 2) ha.le))
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_mul]
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (rest_bound h) hu))
    (div_le_div_of_nonneg_left hR.le (sq_pos_of_pos hn)
      (show ‖z‖^2 ≤ ‖z‖*‖z-R‖ by rw [sq]; exact mul_le_mul_of_nonneg_left hs hn.le))).trans
  exact le_of_eq (by ring)
lemma norm_line (h : z.re = 0) : ‖z‖^2 = z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,h]
  ring
lemma shift_re (h : z.re = 0) (hR : 0 ≤ R) : (z-R).re ≤ 0 := by simpa [h] using hR
lemma diff_decay (h : z.re = 0) (hR : 0 < R) :
    ‖diff R z‖ ≤ (4 + 2*(4/a+R))/(1+z.im^2) := by
  have ha := a_pos
  by_cases hu : 1 ≤ z.im^2
  · have hn : z ≠ 0 := fun hz => by norm_num [hz] at hu
    have hd := diff_quad h.le hR hn
    rw [norm_line h] at hd
    have hv : 0 < z.im^2 := zero_lt_one.trans_le hu
    refine hd.trans ((div_le_div_iff₀ hv (by positivity)).mpr ?_)
    nlinarith only [hv,mul_nonneg (show 0 ≤ 4/a+R by positivity) (sub_nonneg.mpr hu)]
  · have hd := (norm_sub_le (side z) (side (z-R))).trans
      (add_le_add (side_norm_le h.le) (side_norm_le (shift_re h hR.le)))
    refine hd.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith only [a_lt,lt_of_not_ge hu,mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_ge hu)),
      show 0 ≤ 4/a+R by positivity]
lemma pair_decay (h : z.re = 0) :
    ‖side z + side (-z)‖ ≤ (4 + 8/a)/(1+z.im^2) := by
  have ha := a_pos
  by_cases hu : 1 ≤ z.im^2
  · have hn : z ≠ 0 := fun hz => by norm_num [hz] at hu
    rw [side_split hn,side_split (neg_ne_zero.mpr hn),inv_neg,
      show rest z - z⁻¹ + (rest (-z) - -z⁻¹) = rest z + rest (-z) by ring]
    have he := (norm_add_le _ _).trans (add_le_add (rest_bound h.le)
      (rest_bound (show (-z).re ≤ 0 by simp [h])))
    rw [norm_neg,norm_line h] at he
    refine he.trans ?_
    have hv : 0 < z.im^2 := zero_lt_one.trans_le hu
    rw [←add_div, div_le_div_iff₀ (mul_pos ha hv) (by positivity)]
    field_simp
    nlinarith only [hu,mul_nonneg ha.le hv.le]
  · have hd := (norm_add_le (side z) (side (-z))).trans
      (add_le_add (side_norm_le h.le) (side_norm_le (by simp [h])))
    refine hd.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith only [a_lt,lt_of_not_ge hu,mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_ge hu)),
      show 0 ≤ 8/a by positivity]
end ChenLoghat
end
end

/- LoghatCompact -/
section
noncomputable section
namespace ChenLoghat
open MeasureTheory SmoothingLimit Real Set Filter
lemma lap_interval {f : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hf : tsupport f ⊆ Icc u v) (z : ℂ) :
    smoothlimit_laplace f z = ∫ t in u..v, f t * Complex.exp (z*t) := by
  rw [smoothlimit_laplace,intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc u v
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    dsimp only
    rw [show f x = 0 from by
      by_contra he
      exact hx (hf (subset_closure (show x ∈ Function.support f from he))),zero_mul]
def aux (R d t : ℝ) : ℂ :=
  ↑(max 0 (1-(t-d)/a) * (1 - exp (-R * max 0 (t-d))) * exp (-(t-d)/2) : ℝ)
lemma aux_continuous (R d : ℝ) : Continuous (aux R d) := by unfold aux; fun_prop
lemma aux_before {t d : ℝ} (h : t ≤ d) (R : ℝ) : aux R d t = 0 := by
  simp [aux,max_eq_left (sub_nonpos.mpr h)]
lemma aux_after {t d : ℝ} (h : a+d ≤ t) (R : ℝ) : aux R d t = 0 := by
  have h0 : 1-(t-d)/a ≤ 0 := sub_nonpos.mpr ((one_le_div a_pos).mpr (by linarith))
  simp [aux,max_eq_left h0]
lemma aux_support (R d : ℝ) : tsupport (aux R d) ⊆ Icc d (a+d) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (aux_before h.le R)),
    le_of_not_gt (fun h => hx (aux_after h.le R))⟩
lemma aux_near (R d : ℝ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    aux R d (x+d) = ((1 - (x:ℂ)/a) * (1 - Complex.exp (-(R:ℂ)*x))
      * Complex.exp (-(x:ℂ)/2)) := by
  rw [aux, add_sub_cancel_right,max_eq_right hx.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr hx.2))]
  push_cast
  rfl
lemma aux_laplace (R d : ℝ) (z : ℂ) :
    smoothlimit_laplace (aux R d) z = Complex.exp (z*d) * diff R (z-1/2) := by
  have hp := a_pos
  rw [lap_interval (by linarith : d ≤ a+d) (aux_support R d)]
  have h := intervalIntegral.integral_comp_add_right
    (f:=fun x : ℝ => aux R d x * Complex.exp (z*x)) (a:=0) (b:=a) d
  rw [zero_add] at h
  rw [← h,diff,side,side,← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hp.le] at hx
  rw [aux_near R d hx, Complex.ofReal_add]
  rw [show z*((x:ℂ)+d) = z*d + z*x by ring,
    show (z-1/2)*(x:ℂ) = -(x:ℂ)/2 + z*x by ring,
    show (z-1/2-(R:ℂ))*(x:ℂ) = -(x:ℂ)/2 + z*x + -(R:ℂ)*x by ring]
  simp only [Complex.exp_add]
  ring
lemma aux_empty {d : ℝ} (hd : 0 < d) (hsm : a+d < log 2) (R : ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (aux R d) = 0 := by
  have hh (n : ℕ) : aux R d (log n) = 0 := by
    rcases n with _|_|n
    · exact aux_before (by simpa using hd.le) R
    · exact aux_before (by simpa using hd.le) R
    · apply aux_after _ R
      exact hsm.le.trans (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n+2 by omega)))
  simp [smoothlimit_primeSum,hh]
end ChenLoghat
end
end

/- LoghatCross -/
section
noncomputable section
namespace ChenLoghat
open MeasureTheory SmoothingLimit Real Set Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {R : ℝ}
def cTerm (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  smoothlimit_gm_multiplicity χ z * F z
def zTerm (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (z : poissonlimit_zeros χ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z.val : ℂ) * F z.val
def onLine (R : ℝ) (z : ℂ) : ℂ := diff R (z-1/2)
def triv (χ : DirichletCharacter ℂ q) (R : ℝ) (j : ℕ) : ℂ :=
  onLine R (GoldbachR581.dirichletTrivialZero χ j)
lemma cTransfer (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) :
    (Summable (fun z => ‖zTerm χ F z‖) ↔ Summable (fun z => ‖cTerm χ F z‖)) ∧
    (∑' z, cTerm χ F z) = (∑' z, zTerm χ F z) := by
  classical
  let A : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G := fun z : ℂ => (analyticOrderNatAt χ.LFunction z : ℂ) * F z
  have h (z : ℂ) : cTerm χ F z = A.indicator G z := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,cTerm,smoothlimit_gm_multiplicity,ite_eq_left (show 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 from hz)]
    · rw [indicator_of_notMem hz,cTerm,smoothlimit_gm_multiplicity,ite_eq_right (show ¬(0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from hz),zero_mul]
  have hn (z : ℂ) : ‖cTerm χ F z‖ = A.indicator (fun w => ‖G w‖) z := by
    by_cases hz : z ∈ A <;> simp [h,hz]
  constructor
  · simp_rw [hn]
    exact summable_subtype_iff_indicator (s := A) (f:= fun w => ‖G w‖)
  · simp_rw [h]
    rw [← tsum_subtype]
    rfl
lemma summable_diff (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    Summable (fun z => ‖cTerm χ (onLine R) z‖) := by
  have ha := a_pos
  have hu := DirichletPoisson.poisson_zero_envelope hp (show (0:ℝ)<1 by norm_num)
    (show 0 < 4+2*(4/a+R) by positivity)
  rw [←(cTransfer χ _).1]
  refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
  have hz := smoothlimit_gm_line grh hp z.property
  have hh : (z.val-1/2).re = 0 := by simp [hz]
  rw [zTerm,norm_mul,Complex.norm_natCast,one_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [onLine] using diff_decay hh hR
omit [NeZero q] in
lemma triv_re (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]
omit [NeZero q] in
lemma summable_triv (χ : DirichletCharacter ℂ q) (hR : 0 < R) :
    Summable (fun j => ‖triv χ R j‖) := by
  have ha := a_pos
  have hs : Summable (fun j : ℕ => (((j:ℝ)+1)^2)⁻¹) := by
    have ht : Summable (fun j : ℕ => ((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 ht
  refine (hs.mul_left (4*(4/a+R))).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  let z := GoldbachR581.dirichletTrivialZero χ j - 1/2
  have hz : z.re ≤ -((j:ℝ)+1)/2 := by
    simp only [z,Complex.sub_re,Complex.div_ofNat_re,Complex.one_re]
    linarith only [triv_re χ j,Nat.cast_nonneg (α:=ℝ) j]
  have hb : ((j:ℝ)+1)/2 ≤ ‖z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm z)
    exact le_trans (by linarith only [hz]) (neg_le_abs z.re)
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hb
  apply (diff_quad (by linarith only [hz,Nat.cast_nonneg (α:=ℝ) j] : z.re ≤ 0) hR (norm_pos_iff.mp hn)).trans
  have hc : 0 < ((j:ℝ)+1)/2 := by positivity
  exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le hb 2)).trans (le_of_eq (by rw [div_pow, div_div_eq_mul_div]; simp only [div_eq_mul_inv];ring))
end ChenLoghat
end
end

/- LoghatShift -/
section
noncomputable section
namespace ChenLoghat
open MeasureTheory SmoothingLimit Real Set Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {R : ℝ}
variable {ι : Type} {F z : ι → ℂ}
def move (F z : ι → ℂ) (d : ℝ) (i : ι) : ℂ := Complex.exp (z i*d)*F i
lemma move_bound (hb : ∀ i, F i ≠ 0 → (z i).re ≤ 1) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (i : ι) : ‖move F z d i‖ ≤ exp 1 * ‖F i‖ := by
  by_cases h : F i = 0
  · simp [move,h]
  rw [move,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact (mul_le_of_le_one_left hd (hb i h)).trans hu
lemma move_limit (hb : ∀ i, F i ≠ 0 → (z i).re ≤ 1) (hs : Summable (fun i => ‖F i‖)) :
    Tendsto (fun d : ℝ => ∑' i, move F z d i) (𝓝[>] 0) (𝓝 (∑' i, F i)) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (exp 1))
  · intro i
    have hu : Continuous (fun d : ℝ => move F z d i) := by unfold move; fun_prop
    simpa [move] using hu.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with d hd hu
    exact move_bound hb (le_of_lt hd) (le_of_lt hu)
lemma cRe (χ : DirichletCharacter ℂ q) (R : ℝ) (z : ℂ) :
    cTerm χ (onLine R) z ≠ 0 → z.re ≤ 1 := by
  by_contra! h
  exact h.1 (by simp [cTerm,smoothlimit_gm_multiplicity,not_lt.mpr h.2.le])
def pole (q : ℕ) (R : ℝ) : ℂ := if q=1 then onLine R 1 else 0
lemma aux_shift (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R)
    {d : ℝ} (hd : 0 < d) (ha : a+d < log 2) :
    (∑' z, move (cTerm χ (onLine R)) id d z) =
      Complex.exp d * pole q R - ∑' j, move (triv χ R) (GoldbachR581.dirichletTrivialZero χ) d j := by
  have hu : d ≤ 1 := by linarith only [ha,a_pos,log_two_lt_d9]
  have hs := ((summable_diff grh hp hR).mul_left (exp 1)).of_nonneg_of_le
    (fun z : ℂ => norm_nonneg (move (cTerm χ (onLine R)) id d z)) (move_bound (cRe χ R) hd.le hu)
  have he (z : ℂ) :
      GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (aux R d)) z =
        move (cTerm χ (onLine R)) id d z := by
    rw [←smoothlimit_gm_term_eq,aux_laplace,move,cTerm,onLine,id_eq,mul_left_comm]
  have h := smoothlimit_gm_continuous_formula grh hp (aux_continuous R d)
    hd (aux_support R d) (by simpa only [he] using hs)
  rw [aux_empty hd ha R q χ] at h
  simp_rw [he,aux_laplace] at h
  rw [eq_comm,sub_eq_zero] at h
  rw [←h,pole]
  simp only [move,triv,onLine,one_mul,mul_ite,mul_zero]
lemma aux_limit (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    (∑' z, zTerm χ (onLine R) z) = pole q R - ∑' j, triv χ R j := by
  have hc := move_limit (z:=id) (cRe χ R) (summable_diff grh hp hR)
  have ht := move_limit (z:=GoldbachR581.dirichletTrivialZero χ)
    (fun j _ => (triv_re χ j).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) j])) (summable_triv χ hR)
  have hu : Tendsto (fun d : ℝ => Complex.exp (d:ℂ)*pole q R) (𝓝[>] 0) (𝓝 (pole q R)) := by
    have he : Continuous (fun d : ℝ => Complex.exp (d:ℂ)*pole q R) := by fun_prop
    simpa using (he.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  rw [←(cTransfer χ _).2]
  apply tendsto_nhds_unique hc
  apply (hu.sub ht).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr a_lt_log_two))] with d hd hu
  exact (aux_shift grh hp hR hd (by change d < log 2-a at hu;linarith)).symm
end ChenLoghat
end
end

/- LoghatTail -/
section
noncomputable section
namespace ChenLoghat
open Real Finset Filter
def hTerm (k j : ℕ) : ℝ :=
  let u := 2*(j:ℝ)+(k:ℝ)/2
  (exp (-u*a)-1+u*a)/(a*u^2)
def hFee (k : ℕ) : ℝ := if k = 1 then 0.949 else if k = 3 then 0.676 else 0.447
lemma pole_le : (exp (a/2)-1-a/2)/(a*(1/2)^2) ≤ 0.302 := by
  have ha := a_pos
  rw [exp_half_a,div_le_iff₀ (by positivity)]
  unfold a
  linarith only [xi_sqrt_bounds.2,log_three_gt_d9]
private lemma trap {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ 1/(2*x) + 1/(2*(x+1)) := by
  have hp : 0 < x+1 := by linarith
  have h := Real.self_le_sinh_iff.mpr (sub_nonneg.mpr (log_le_log hx
    (by linarith only [hx] : x ≤ x+1)))
  rw [Real.sinh_eq,exp_neg,exp_sub,exp_log hp,exp_log hx] at h
  apply h.trans_eq
  field_simp
  ring
def feeTail (x : ℝ) : ℝ := log x - 1/(2*x) + 1/(2*a*(x-1/2))
lemma feeTail_ge {x : ℝ} (hx : 1 ≤ x) : log x ≤ feeTail x := by
  have hv : 0 < x-1/2 := by linarith
  have ha := a_pos
  have h : 1/(2*x) ≤ 1/(2*a*(x-1/2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a_lt.le hv.le]
  unfold feeTail
  linarith only [h]
lemma feeTail_succ {x : ℝ} (hx : 1 ≤ x) :
    feeTail (x+1)-feeTail x ≤ 1/x - 1/(2*a*x^2) := by
  have h : 0 < x := by linarith only [hx]
  have hm : 0 < x-1/2 := by linarith only [hx]
  have ha := a_pos
  have hm' : 0 < 2*x-1 := by linarith only [hx]
  have hh : 1/(2*a*x^2) ≤ 1/(2*a*(x-1/2)) - 1/(2*a*(x+1-1/2)) := by
    rw [show x+1-1/2 = x+1/2 by ring,
      show 1/(2*a*(x-1/2)) - 1/(2*a*(x+1/2)) = 1/(2*a*((x-1/2)*(x+1/2))) by
        field_simp [hm'.ne']; ring]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  have ht : 1/x = 1/(2*x) + 1/(2*x) := by ring
  unfold feeTail
  linarith only [trap h,hh,ht]
lemma fee_step (k n : ℕ) (hn : 12 ≤ n) :
    feeTail ((↑(n+1):ℝ)+k/4) - feeTail ((n:ℝ)+k/4) ≤ 2*hTerm k n := by
  have ha := a_pos
  have hx : 1 ≤ (n:ℝ)+k/4 := by
    have h : (12:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h,Nat.cast_nonneg (α:=ℝ) k]
  rw [Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ)]
  apply (feeTail_succ hx).trans
  unfold hTerm
  dsimp only
  rw [show 2*(n:ℝ)+(k:ℝ)/2 = 2*((n:ℝ)+k/4) by ring]
  generalize (n:ℝ)+k/4 = u at *
  have hu : 0 < u := by linarith
  field_simp
  linarith only [exp_pos (-(u*2*a))]
theorem harmonic_of (k : ℕ) (h : feeTail (12+(k:ℝ)/4) - log π + hFee k ≤
    2 * ∑ j ∈ range 12, hTerm k j) :
    ∀ᶠ n : ℕ in atTop, log ((n:ℝ)/π) + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
  have hh (n : ℕ) (hn : 12 ≤ n) :
      feeTail ((n:ℝ)+k/4) - log π + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
    induction n, hn using Nat.le_induction with
    | base => simpa using h
    | succ n hn ih =>
      rw [sum_range_succ]
      linarith only [fee_step k n hn,ih]
  filter_upwards [eventually_ge_atTop 12] with n hn
  have hp : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by linarith only [hp]
  have he : (n:ℝ) ≤ (n:ℝ)+k/4 := le_add_of_nonneg_right (by positivity)
  have hl := (log_le_log hp' he).trans (feeTail_ge (by linarith only [hp,he]))
  rw [log_div hp'.ne' pi_pos.ne']
  linarith only [hl,hh n hn]
end ChenLoghat
end
end

/- LoghatTrivial -/
section
noncomputable section
namespace ChenLoghat
open Real Filter Finset
open scoped Topology
variable {q : ℕ} {k : ℕ}
def index (χ : DirichletCharacter ℂ q) : ℕ := by
  classical
  exact if q = 1 then 5 else if χ.Even then 1 else 3
lemma index_cases (χ : DirichletCharacter ℂ q) :
    index χ = 1 ∨ index χ = 3 ∨ index χ = 5 := by
  classical
  unfold index
  split_ifs <;> simp
lemma index_pos (χ : DirichletCharacter ℂ q) : 0 < index χ := by
  rcases index_cases χ with h|h|h <;> omega
lemma zero_index (χ : DirichletCharacter ℂ q) (j : ℕ) :
    GoldbachR581.dirichletTrivialZero χ j - 1/2 =
      Complex.ofReal (-(2*(j:ℝ)+(index χ:ℝ)/2)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero index
  split_ifs <;> push_cast <;> ring
lemma side_hTerm (hk : 0 < k) (j : ℕ) :
    side (Complex.ofReal (-(2*(j:ℝ)+(k:ℝ)/2))) = Complex.ofReal (hTerm k j) := by
  rw [side_real (by exact neg_ne_zero.mpr (by positivity)), hTerm]
  simp only [neg_sq,neg_mul,sub_neg_eq_add]
lemma triv_exact (χ : DirichletCharacter ℂ q) (n j : ℕ) :
    (triv χ (2*n) j).re = hTerm (index χ) j - hTerm (index χ) (n+j) := by
  rw [triv,onLine,zero_index,diff,side_hTerm (index_pos χ),
    show Complex.ofReal (-(2*(j:ℝ)+(index χ:ℝ)/2)) - Complex.ofReal (2*n) =
      Complex.ofReal (-(2*((n+j:ℕ):ℝ)+(index χ:ℝ)/2)) by push_cast; ring,
    side_hTerm (index_pos χ)]
  simp
lemma hTerm_limit (hk : 0 < k) : Tendsto (hTerm k) atTop (𝓝 0) := by
  have ha := a_pos
  have ht : Tendsto (fun j : ℕ => 2*(j:ℝ)+(k:ℝ)/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  apply squeeze_zero (fun j => ?_) (fun j => ?_) (tendsto_inv_atTop_zero.comp ht)
  · have hm := Real.add_one_le_exp (-(2*(j:ℝ)+(k:ℝ)/2)*a)
    exact div_nonneg (by linarith only [hm]) (by positivity)
  · let u := 2*(j:ℝ)+(k:ℝ)/2
    have hu : 0 < u := by unfold u; positivity
    change (exp (-u*a)-1+u*a)/(a*u^2) ≤ u⁻¹
    rw [div_le_iff₀ (by positivity)]
    have he := Real.exp_le_one_iff.mpr (show -u*a ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    rw [sq,mul_left_comm u⁻¹, inv_mul_cancel_left₀ hu.ne']
    linarith
lemma telescopic {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (n : ℕ)
    (hs : Summable (fun j => f j - f (n+j))) :
    (∑' j, (f j-f (n+j))) = ∑ j ∈ range n, f j := by
  have hp : Tendsto (fun m : ℕ => ∑ j ∈ range n, f (m+j)) atTop (𝓝 0) := by
    have h (j : ℕ) (_ : j ∈ range n) : Tendsto (fun m : ℕ => f (m+j)) atTop (𝓝 0) :=
      hf.comp (tendsto_add_atTop_nat j)
    simpa using tendsto_finsetSum (range n) h
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  simpa only [sub_zero] using ((tendsto_const_nhds (x:=∑ j ∈ range n, f j)).sub hp).congr
    (f₂:=fun m => ∑ j ∈ range m, (f j-f (n+j))) (fun m => by
      rw [sum_sub_distrib]
      have h₁ := sum_range_add f n m
      have h₂ := sum_range_add f m n
      rw [Nat.add_comm m n] at h₂
      linarith)
lemma triv_total (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    (∑' j, triv χ (2*n) j).re = ∑ j ∈ range n, hTerm (index χ) j := by
  have hs := (summable_triv χ (show (0:ℝ)<2*n by positivity)).of_norm
  rw [Complex.re_tsum hs]
  simp_rw [triv_exact]
  exact telescopic (hTerm_limit (index_pos χ)) n
    ((Complex.reCLM.summable hs).congr (triv_exact χ n))
end ChenLoghat
end
end

/- LoghatPrefix -/
section
noncomputable section
namespace ChenLoghat
open Real Finset Filter
lemma a_lower : 0.549306 ≤ a := by unfold a; linarith only [log_three_gt_d9]
def hLower (k j : ℕ) : ℝ :=
  let u := 2*(j:ℝ)+(k:ℝ)/2
  1/u + (1/(3^j*1.316076^k)-1)/(0.549306*u^2)
lemma hLower_le {k : ℕ} (hk : 0 < k) (j : ℕ) : hLower k j ≤ hTerm k j := by
  let u := 2*(j:ℝ)+(k:ℝ)/2
  have hu : 0 < u := by unfold u; positivity
  have ha := a_pos
  have he : exp (-u*a) = 1/(3^j * exp (a/2)^k) := by
    rw [neg_mul,exp_neg,one_div]
    have ht : u*a = j*(2*a) + k*(a/2) := by unfold u; ring
    rw [ht,exp_add,exp_nat_mul,exp_nat_mul,show 2*a = log 3 by unfold a; ring,
      exp_log (by norm_num)]
  have hep : exp (a/2) ≤ 1.316076 := by rw [exp_half_a]; linarith only [xi_sqrt_bounds.2]
  have he' : 1/(3^j*(1.316076:ℝ)^k) ≤ exp (-u*a) := by
    rw [he]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hep _) (by positivity)
  have hel : exp (-u*a) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) ha.le)
  change 1/u + (1/(3^j*(1.316076:ℝ)^k)-1)/(0.549306*u^2) ≤
    (exp (-u*a)-1+u*a)/(a*u^2)
  rw [add_div,show u*a/(a*u^2) = 1/u by field_simp,add_comm (1/u)]
  apply add_le_add_left
  apply le_trans (div_le_div_of_nonneg_right (sub_le_sub_right he' 1) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right a_lower (sq_nonneg u))
    (sub_nonpos.mpr hel)
theorem log12 {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hp : 12+(k:ℝ)/4 ≤ 3.141592*(∑ i ∈ range 12, t^i/(i.factorial:ℝ))) :
    log (12+(k:ℝ)/4) - log π ≤ t := by
  rw [← log_div (by positivity) pi_pos.ne',log_le_iff_le_exp (by positivity),
    div_le_iff₀ pi_pos,mul_comm]
  exact hp.trans (mul_le_mul pi_gt_d6.le (Real.sum_le_exp_of_nonneg ht 12)
    (sum_nonneg (fun _ _ => by positivity)) pi_pos.le)
theorem early_fee {k : ℕ} (hk : 0 < k) {t : ℝ} (hl : log (12+(k:ℝ)/4) - log π ≤ t)
    (h : t - 1/(2*(12+(k:ℝ)/4)) + 1/(2*0.549306*(12+(k:ℝ)/4-1/2)) + hFee k ≤
      2*∑ j ∈ range 12, hLower k j) :
    feeTail (12+(k:ℝ)/4) - log π + hFee k ≤ 2 * ∑ j ∈ range 12, hTerm k j := by
  have hh : (0:ℝ) < 12+k/4-1/2 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hc : 1/(2*a*(12+(k:ℝ)/4-1/2)) ≤ 1/(2*0.549306*(12+(k:ℝ)/4-1/2)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a_lower (by norm_num)) hh.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range 12) (fun j _ => hLower_le hk j)) (by norm_num : (0:ℝ) ≤ 2))
  unfold feeTail
  linarith only [hc,hl,h]
end ChenLoghat
end
end

/- LoghatHarmonic -/
section
noncomputable section
namespace ChenLoghat
open Real Finset Filter
private lemma block1 :
    feeTail (12+(1:ℕ)/4) - log π + hFee 1 ≤ 2 * ∑ j ∈ range 12, hTerm 1 j := by
  apply early_fee (t:=1.3610) (by decide)
  · apply log12 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial]
  · norm_num [hLower,hFee,sum_range_succ]
private lemma block3 :
    feeTail (12+(3:ℕ)/4) - log π + hFee 3 ≤ 2 * ∑ j ∈ range 12, hTerm 3 j := by
  apply early_fee (t:=1.4010) (by decide)
  · apply log12 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial]
  · norm_num [hLower,hFee,sum_range_succ]
private lemma block5 :
    feeTail (12+(5:ℕ)/4) - log π + hFee 5 ≤ 2 * ∑ j ∈ range 12, hTerm 5 j := by
  apply early_fee (t:=1.4394) (by decide)
  · apply log12 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial]
  · norm_num [hLower,hFee,sum_range_succ]
theorem harmonic (k : ℕ) (hk : k=1 ∨ k=3 ∨ k=5) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n:ℝ)/Real.pi) + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
  apply harmonic_of
  rcases hk with rfl|rfl|rfl
  · exact block1
  · exact block3
  · exact block5
end ChenLoghat
end
end

/- LoghatWindow -/
section
noncomputable section
namespace ChenLoghat
open MeasureTheory SmoothingLimit Real Set
def mainWin (X t : ℝ) : ℂ :=
  Complex.ofReal (hat (t-X) * exp (-(t-X)/2))
lemma mainWin_continuous (X : ℝ) : Continuous (mainWin X) := by
  unfold mainWin hat
  fun_prop
lemma mainWin_support (X : ℝ) : tsupport (mainWin X) ⊆ Icc (X-a) (X+a) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have hm := abs_lt.mp (hat_pos_of_ne (x:=t-X) (fun he => ht (by simp [mainWin,he])))
  constructor <;> linarith
private lemma window_right (X : ℝ) (z : ℂ) :
    (∫ t : ℝ in 0..a, mainWin X (X+t) * Complex.exp (z*↑(X+t))) =
      Complex.exp (z*X) * side (z-1/2) := by
  have hp := a_pos
  rw [side,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le hp.le] at ht
  rw [mainWin,add_sub_cancel_left,hat,abs_of_nonneg ht.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr ht.2))]
  push_cast
  rw [show z*((X:ℂ)+t) = z*X + z*t by ring,
    show (z-1/2)*(t:ℂ) = -(t:ℂ)/2 + z*t by ring]
  simp only [Complex.exp_add]
  ring
private lemma window_left (X : ℝ) (z : ℂ) :
    (∫ t : ℝ in 0..a, mainWin X (X-t) * Complex.exp (z*↑(X-t))) =
      Complex.exp (z*X) * side (-(z-1/2)) := by
  have hp := a_pos
  rw [side,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le hp.le] at ht
  rw [mainWin,show X-t-X = -t by ring,hat,abs_neg,abs_of_nonneg ht.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr ht.2)),neg_neg]
  push_cast
  rw [show z*((X:ℂ)-t) = z*X + -(z*t) by ring,
    show -(z-1/2)*(t:ℂ) = (t:ℂ)/2 + -(z*t) by ring]
  simp only [Complex.exp_add]
  ring
lemma mainWin_laplace (X : ℝ) (z : ℂ) :
    smoothlimit_laplace (mainWin X) z =
      Complex.exp (z*X) * (side (z-1/2) + side (-(z-1/2))) := by
  have hp := a_pos
  have hf : Continuous (fun t => mainWin X t * Complex.exp (z*t)) :=
    (mainWin_continuous X).mul (by fun_prop)
  rw [lap_interval (by linarith : X-a ≤ X+a) (mainWin_support X),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (X-a) X) (hf.intervalIntegrable X (X+a))]
  have hl := intervalIntegral.integral_comp_sub_left
    (f:=fun t : ℝ => mainWin X t * Complex.exp (z*t)) (a:=0) (b:=a) X
  have hr := intervalIntegral.integral_comp_add_left
    (f:=fun t : ℝ => mainWin X t * Complex.exp (z*t)) (a:=0) (b:=a) X
  rw [sub_zero] at hl
  rw [add_zero] at hr
  rw [← hl, ← hr, mul_add,add_comm]
  rw [window_right,window_left]
lemma mainWin_pole {N : ℕ} (hn : 0 < N) :
    Complex.ofReal (scale / √xi) * smoothlimit_laplace (mainWin (log ((N:ℝ)*xi))) 1 =
      Complex.ofReal ((N:ℝ)/6) := by
  have hx := xi_pos
  have hp := a_pos
  have he := Real.one_lt_exp_iff.mpr (half_pos hp)
  have hu : 0 < exp (a/2) + exp (-(a/2)) - 2 := by
    rw [exp_neg, ← one_div]
    field_simp
    nlinarith only [sq_pos_of_pos (sub_pos.mpr he)]
  rw [mainWin_laplace,one_mul,← Complex.ofReal_exp,Real.exp_log (by positivity),
    show (1-1/2:ℂ) = Complex.ofReal (1/2) by norm_num,
    ← Complex.ofReal_neg,side_real (by norm_num),side_real (by norm_num),
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [show (1/2:ℝ)*a = a/2 by ring,show -(1/2:ℝ)*a = -(a/2) by ring,scale]
  field_simp
  rw [sq_sqrt hx.le]
  ring
end ChenLoghat
end
end

/- LoghatMass -/
section
noncomputable section
namespace ChenLoghat
open Real SmoothingLimit Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {R : ℝ}
def mWeight (χ : DirichletCharacter ℂ q) (z : poissonlimit_zeros χ) : ℝ :=
  (analyticOrderNatAt χ.LFunction z.val : ℝ) * (side (z.val-1/2)).re
def mass (χ : DirichletCharacter ℂ q) : ℝ := 2*∑' z, mWeight χ z
lemma on_axis (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (z : poissonlimit_zeros χ) :
    (z.val-1/2).re = 0 := by simp [smoothlimit_gm_line grh hp z.property]
lemma weight_nonnegative (grh : smoothlimit_grh) (hp : χ.IsPrimitive)
    (z : poissonlimit_zeros χ) : 0 ≤ mWeight χ z :=
  mul_nonneg (Nat.cast_nonneg _) (side_nonneg (on_axis grh hp z))
lemma weight_majorant (grh : smoothlimit_grh) (hp : χ.IsPrimitive)
    (hR : 0 < R) (z : poissonlimit_zeros χ) :
    mWeight χ z ≤ (zTerm χ (onLine R) z).re +
      (1+2/(a*R))*((analyticOrderNatAt χ.LFunction z.val : ℝ)*(R/(R^2+z.val.im^2))) := by
  have h := side_line_re_le (on_axis grh hp z) hR
  simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero] at h
  simp only [mWeight,zTerm,onLine,diff,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.sub_re]
  linarith only [mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt χ.LFunction z.val))]
lemma one_mass (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    Summable (mWeight χ) ∧ mass χ ≤
      2*(pole q R - ∑' j, triv χ R j).re + 2*(1+2/(a*R))*poissonlimit_sum χ R := by
  have hs := ((cTransfer χ _).1.mpr (summable_diff grh hp hR)).of_norm
  have hh : Summable (fun z => (zTerm χ (onLine R) z).re) := Complex.reCLM.summable hs
  have ht := (poissonlimit_summable χ hp hR).mul_left (1+2/(a*R))
  have hu := hh.add ht
  have hm := hu.of_nonneg_of_le (weight_nonnegative grh hp) (weight_majorant grh hp hR)
  refine ⟨hm, ?_⟩
  have h := hm.tsum_le_tsum (weight_majorant grh hp hR) hu
  rw [hh.tsum_add ht, ←Complex.re_tsum hs, aux_limit grh hp hR, tsum_mul_left] at h
  unfold mass poissonlimit_sum
  linarith only [h]
lemma summable_mass (grh : smoothlimit_grh) (hp : χ.IsPrimitive) : Summable (mWeight χ) :=
  (one_mass grh hp (show (0:ℝ)<1 by norm_num)).1
lemma pole_bound (q : ℕ) {n : ℕ} (hn : 0 < n) :
    2*(pole q (2*n)).re ≤ if q=1 then 0.604 else 0 := by
  unfold pole
  by_cases h : q=1
  · rw [ite_eq_left h,ite_eq_left h,onLine,diff,show (1:ℂ)-1/2=1/2 by ring,
      Complex.sub_re]
    have h0 : (side (1/2)).re ≤ 0.302 := by
      have ht := side_real (show (1/2:ℝ)≠0 by norm_num)
      have he : (1/2:ℝ)*a = a/2 := by ring
      rw [he] at ht
      rw [show (1/2:ℂ) = Complex.ofReal (1/2) by norm_num,ht,Complex.ofReal_re]
      exact pole_le
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hz : 1/2 - (2*(n:ℝ)) < 0 := by linarith
    rw [show (1/2:ℂ) - Complex.ofReal (2*n) = Complex.ofReal (1/2-2*n) by push_cast;ring,
      side_real hz.ne,Complex.ofReal_re]
    have ha := a_pos
    have hx : 0 ≤ (exp ((1/2-2*n)*a)-1-(1/2-2*(n:ℝ))*a)/(a*(1/2-2*n)^2) :=
      div_nonneg (by linarith only [Real.add_one_le_exp ((1/2-2*n)*a)]) (by positivity)
    linarith only [h0,hx]
  · simp [h]
lemma mass_before_limit (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ∀ᶠ n : ℕ in atTop, mass χ ≤
      2*(1+2/(a*(2*n)))*poissonlimit_sum χ (2*n) -
      log ((n:ℝ)/π) - hFee (index χ) + (if q=1 then 0.604 else 0) := by
  filter_upwards [harmonic (index χ) (index_cases χ),eventually_gt_atTop (0:ℕ)] with n hm hn
  have h := (one_mass grh hp (show (0:ℝ)<2*n by positivity)).2
  rw [Complex.sub_re,triv_total χ hn] at h
  linarith only [h,hm,pole_bound q hn]
end ChenLoghat
end
end

/- LoghatMainTriv -/
section
noncomputable section
namespace ChenLoghat
open MeasureTheory SmoothingLimit Real Set
variable {q N : ℕ}
def centre (N : ℕ) : ℝ := log ((N:ℝ)*xi)
lemma large (hN : 21 ≤ log N) : 0 < N := by
  by_contra! h
  have : N=0 := by omega
  norm_num [this] at hN
lemma centre_size (hN : 21 ≤ log N) : 1 ≤ centre N - a := by
  have hn := large hN
  have hv : log 4 < 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  rw [centre,log_mul (by positivity) xi_pos.ne',log_xi]
  linarith only [hN,hv]
lemma root_size (hN : 21 ≤ log N) : 16000 ≤ √(N:ℝ) := by
  have hn := large hN
  have hp : 0 < √(N:ℝ) := by positivity
  apply le_trans _ (show exp 10 ≤ √(N:ℝ) from ?_)
  · rw [show (10:ℝ) = (↑(10:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (16000:ℝ) ≤ 2.7^10)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 10)
  rw [←Real.le_log_iff_exp_le hp,Real.log_sqrt (by positivity)]
  linarith only [hN]
lemma main_triv_term (χ : DirichletCharacter ℂ q) (j : ℕ) (hN : 21 ≤ log N) :
    ‖smoothlimit_laplace (mainWin (centre N)) (GoldbachR581.dirichletTrivialZero χ j)‖ ≤
       4*(1/2:ℝ)^j := by
  have hx := centre_size hN
  have h := a_pos
  have hu : centre N-a ≤ centre N+a := by linarith
  rw [lap_interval hu (mainWin_support _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*(1/2:ℝ)^j) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    have ht := mul_le_mul_of_nonneg_left (show centre N+a-(centre N-a) ≤ 2 by
      linarith only [a_lt]) (show (0:ℝ) ≤ 2*(1/2:ℝ)^j by positivity)
    linarith only [ht]
  intro t ht
  rw [uIoc_of_le hu] at ht
  have hm : ‖mainWin (centre N) t‖ ≤ 2 := by
    rw [mainWin, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (hat_nonneg _) (exp_pos _).le)]
    apply (mul_le_of_le_one_left (exp_pos _).le (hat_le_one _)).trans
    rw [←Real.le_log_iff_exp_le (by norm_num)]
    linarith only [ht.1,a_lt,Real.log_two_gt_d9]
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine mul_le_mul hm ?_ (exp_pos _).le (by norm_num)
  have hv : exp (-(2*(j:ℝ))) ≤ (1/2:ℝ)^j := by
    rw [show -(2*(j:ℝ)) = (j:ℝ)*(-2) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (2:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]).trans (exp_le_exp.mpr (by norm_num)))
  have h1 : 1 ≤ t := hx.trans ht.1.le
  have hz := triv_re χ j
  refine (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hz (zero_le_one.trans h1)).trans ?_)).trans hv
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr h1)]
lemma main_triv_sum (χ : DirichletCharacter ℂ q) (hN : 21 ≤ log N) :
    ‖∑' j, smoothlimit_laplace (mainWin (centre N)) (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 8 := by
  let F := fun j => smoothlimit_laplace (mainWin (centre N)) (GoldbachR581.dirichletTrivialZero χ j)
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 4
  have ht := hs.summable.of_nonneg_of_le (fun j => norm_nonneg (F j)) (fun j => main_triv_term χ j hN)
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum (fun j => main_triv_term χ j hN)
    hs.summable).trans (by rw [hs.tsum_eq];norm_num))
end ChenLoghat
end
end

/- LoghatSamples -/
section
noncomputable section
namespace ChenLoghat
open Real SmoothingLimit
lemma scaled_primes {N p : ℕ} (hn : 0 < N) (hp : 0 < p) :
    Complex.ofReal (scale / √xi) * mainWin (log ((N:ℝ)*xi)) (log p) =
      Complex.ofReal (shape ((p:ℝ)/N)) := by
  have hx := xi_pos
  have h₁ : 0 < (p:ℝ)/N := by positivity
  have hd : log p - log ((N:ℝ)*xi) = log ((p:ℝ)/N) - log xi := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hx.ne']
    ring
  rw [mainWin,← Complex.ofReal_mul,shape,hd,neg_sub,Real.exp_half,Real.exp_sub,
    Real.exp_log hx,Real.exp_log h₁,Real.sqrt_div hx.le]
  congr 1
  field_simp
lemma primeSum_eq {N q : ℕ} (hn : 0 < N) (χ : DirichletCharacter ℂ q) :
    Complex.ofReal (scale / √xi) * smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (mainWin (log ((N:ℝ)*xi))) =
      ∑ n ∈ Finset.range N, (raw N n : ℂ) * χ n := by
  have hm (n : ℕ) : Complex.ofReal (scale / √xi) *
      (smoothlimit_gm_coefficient χ n * mainWin (log ((N:ℝ)*xi)) (log n)) =
      (raw N n : ℂ) * χ n := by
    by_cases he : n = 0
    · simp [he,raw,smoothlimit_gm_coefficient]
    rw [smoothlimit_gm_coefficient,raw,Complex.ofReal_mul,← scaled_primes hn (Nat.pos_of_ne_zero he)]
    ring
  rw [smoothlimit_primeSum,← tsum_mul_left]
  simp_rw [hm]
  apply tsum_eq_sum
  intro n he
  have hg : (N:ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp he)
  have ht : shape ((n:ℝ)/N) = 0 := by
    by_contra h
    have hh := (shape_support h).2
    have hu : 1 ≤ (n:ℝ)/N := (one_le_div (by positivity)).mpr hg
    linarith
  simp [raw,ht]
end ChenLoghat
end
end

/- LoghatPoisson -/
section
noncomputable section
namespace ChenLoghat
open SmoothingLimit Real Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma charge_limit (hp : χ.IsPrimitive) :
    Tendsto (fun n : ℕ =>
      2*(1+2/(a*(2*n)))*poissonlimit_sum χ (2*n)-log ((n:ℝ)/π)) atTop (𝓝 (log q)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ha := a_pos
  have hu : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hp₀ := (poissonlimit_tendsto χ hp).comp hu
  have hs : Tendsto (fun n : ℕ => 2/(a*(2*n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hu.const_mul_atTop ha)
  have ht : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hs.const_add 1).const_mul 2).mul hp₀).add
    ((ht.div_const a).add ((hs.mul_const (log q-log π)).add_const (log q)))
  simp only [Function.comp_apply,mul_zero,zero_div,zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [show (q:ℝ)*(2*n)/(2*π) = q*((n:ℝ)/π) by ring,
    Real.log_mul hq.ne' (by positivity), Real.log_div hnp.ne' Real.pi_pos.ne']
  field_simp
  ring
lemma mass_upper (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    mass χ ≤ log q - hFee (index χ) + (if q=1 then 0.604 else 0) :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    (((charge_limit hp).sub_const (hFee (index χ))).add_const _) (mass_before_limit grh hp)
lemma scale_bounds : 0.45818 ≤ scale ∧ scale ≤ 0.4583 := by
  have hf : 0 < 2*√xi-1 := by linarith only [xi_sqrt_bounds.1]
  rw [scale_eq, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have h := Real.log_three_gt_d9
  have h' := Real.log_three_lt_d9
  have hu := pow_le_pow_left₀ hf.le
    (show 2*√xi-1 ≤ 2*0.658038-1 by linarith only [xi_sqrt_bounds.2]) 2
  have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*0.658037-1)
    (show 2*0.658037-1 ≤ 2*√xi-1 by linarith only [xi_sqrt_bounds.1]) 2
  unfold a
  constructor <;> linarith only [h,h',hu,hd]
lemma mass_price (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    scale * mass χ ≤ 0.4583 * log q + fee χ - 0.0005 := by
  classical
  have hb := mul_le_mul_of_nonneg_left (mass_upper grh hp) scale_pos.le
  have hu := mul_le_mul_of_nonneg_right scale_bounds.2 (Real.log_natCast_nonneg q)
  unfold fee
  by_cases h : q = 1
  · rw [ite_eq_left h] at hb ⊢
    rw [show index χ = 5 by simp [index,h],hFee] at hb
    norm_num at hb
    linarith only [hb,hu,scale_bounds.2]
  · rw [ite_eq_right h] at hb ⊢
    by_cases he : χ.Even
    · rw [ite_eq_left he]
      rw [show index χ = 1 by simp [index,h,he], hFee] at hb
      norm_num at hb
      linarith only [hb,hu,scale_bounds.1]
    · rw [ite_eq_right he]
      rw [show index χ = 3 by simp [index,h,he], hFee] at hb
      norm_num at hb
      linarith only [hb,hu,scale_bounds.1]
end ChenLoghat
end
end

/- LoghatCritical -/
section
noncomputable section
namespace ChenLoghat
open SmoothingLimit Real
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma norm_pair {z : ℂ} (hz : z.re = 0) :
    ‖side z + side (-z)‖ = 2*(side z).re := by
  have he : side z + side (-z) = Complex.ofReal (2*(side z).re) := by
    rw [side_neg hz]
    apply Complex.ext <;> simp
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) (side_nonneg hz))]
lemma main_critical_term (grh : smoothlimit_grh) (hp : χ.IsPrimitive)
    (X : ℝ) (z : poissonlimit_zeros χ) :
    ‖zTerm χ (smoothlimit_laplace (mainWin X)) z‖ = (2*exp (X/2))*mWeight χ z := by
  have hu := smoothlimit_gm_line grh hp z.property
  rw [zTerm,norm_mul,Complex.norm_natCast, mainWin_laplace,norm_mul,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,hu,show (1/2:ℝ)*X = X/2 by ring, norm_pair (on_axis grh hp z),mWeight]
  ring
lemma main_critical (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (X : ℝ) :
    let F := fun z => GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (mainWin X)) z
    Summable (fun z => ‖F z‖) ∧ ‖∑' z, F z‖ ≤ exp (X/2)*mass χ := by
  let W := smoothlimit_laplace (mainWin X)
  have h : Summable (fun z => ‖zTerm χ W z‖) :=
    ((summable_mass grh hp).mul_left (2*exp (X/2))).congr
      (fun z => (main_critical_term grh hp X z).symm)
  have hu : ‖∑' z, zTerm χ W z‖ ≤ exp (X/2)*mass χ := by
    refine (norm_tsum_le_tsum_norm h).trans (le_of_eq ?_)
    dsimp only [W]
    simp_rw [main_critical_term grh hp X]
    rw [tsum_mul_left,mass]
    ring
  have he : (fun z => GoldbachR581.dirichletCriticalZeroTerm χ W z) = cTerm χ W :=
    funext (fun z => (smoothlimit_gm_term_eq χ W z).symm)
  change Summable (fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖) ∧
    ‖∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤ _
  have he' (z : ℂ) : GoldbachR581.dirichletCriticalZeroTerm χ W z = cTerm χ W z := congrFun he z
  simp_rw [he']
  rw [(cTransfer χ W).2]
  exact ⟨(cTransfer χ W).1.mp h,hu⟩
end ChenLoghat
end
end

/- LoghatPrime -/
section
noncomputable section
namespace ChenLoghat
open SmoothingLimit Real Finset
open scoped Classical
variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma centre_exp (hN : 21 ≤ log N) :
    exp (centre N/2) = √N * √xi := by
  have hn := large hN
  have hx := xi_pos
  rw [centre, Real.exp_half,Real.exp_log (by positivity),Real.sqrt_mul (by positivity)]
lemma sum_norm (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hN : 21 ≤ log N) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (mainWin (centre N)) -
      (if q=1 then smoothlimit_laplace (mainWin (centre N)) 1 else 0)‖ ≤
       8 + √N * √xi * mass χ := by
  obtain ⟨hs, hu⟩ := main_critical grh hp (centre N)
  have he := smoothlimit_gm_continuous_formula grh hp (mainWin_continuous (centre N))
    (zero_lt_one.trans_le (centre_size hN)) (mainWin_support _) hs
  have ht := main_triv_sum χ hN
  rw [he]
  have htri (x y z : ℂ) : ‖x - y - z - x‖ ≤ ‖y‖ + ‖z‖ := by
    rw [show x - y - z - x = -(y+z) by ring,norm_neg]
    exact norm_add_le _ _
  rw [centre_exp hN] at hu
  exact (htri _ _ _).trans (add_le_add ht hu)
lemma final_price (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hN : 21 ≤ log N) :
    scale / √xi * (8 + √N * √xi * mass χ) ≤ √N * (0.4583*log q + fee χ) := by
  have hs : 0 < √xi := by have := xi_pos; positivity
  have le : scale / √xi ≤ 1 := (div_le_one hs).mpr (by linarith only [scale_bounds.2,xi_sqrt_bounds.1])
  have he : scale / √xi * (√N * √xi * mass χ) = √N * (scale * mass χ) := by
    field_simp
  rw [mul_add,he]
  linarith only [le,root_size hN,
    mul_le_mul_of_nonneg_left (mass_price grh hp) (sqrt_nonneg (N:ℝ))]
theorem primitive_bound (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hN : 21 ≤ log N) :
    ‖(∑ n ∈ range N, (raw N n : ℂ) * χ n) -
      (if q=1 then Complex.ofReal ((N:ℝ)/6) else 0)‖ ≤ √N * (0.4583*log q + fee χ) := by
  have hn := large hN
  have h : (if q=1 then Complex.ofReal ((N:ℝ)/6) else 0) =
      Complex.ofReal (scale / √xi) * (if q=1 then
        smoothlimit_laplace (mainWin (centre N)) 1 else 0) := by
    by_cases hq : q=1
    · rw [ite_eq_left hq,ite_eq_left hq,centre,mainWin_pole hn]
    · simp [hq]
  have hx : 0 ≤ scale/√xi := div_nonneg scale_pos.le (sqrt_nonneg _)
  rw [←primeSum_eq hn χ,h,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_left (sum_norm grh hp hN) hx).trans (final_price grh hp hN)
theorem primitive : PrimitiveBound :=
  fun grh hp hN => primitive_bound grh hp hN
end ChenLoghat
end
end

/- LoghatBand -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open Local Mark DirichletCharacter
set_option maxHeartbeats 1200000 in
local instance roots (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m := complex_roots m
set_option maxHeartbeats 1200000 in
local instance conductorNE {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩
set_option maxHeartbeats 1200000 in
def Deletion (N : ℕ) (z : ℝ) (q : ℕ) : Prop :=
  ∀ {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f),
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
      transform N (raw N) χ‖ ≤ √N * 0.001
set_option maxHeartbeats 1200000 in
theorem support {E : Finset ℕ} (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) :
    Support N d (ChenLoghat.starWeight N E) := by
  intro n _ hw
  have hp : IsPrimePow n := by
    by_contra h
    simp [ChenLoghat.starWeight,raw,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h] at hw
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  by_contra h
  have hd : p ∣ d := by
    by_contra hq
    exact h ((hpr.coprime_iff_not_dvd.mpr hq).pow_left k)
  rw [ChenLoghat.starWeight_pow N E hpr hk.ne',ite_eq_left (he p hpr hd)] at hw
  exact hw rfl
set_option maxHeartbeats 1200000 in
theorem star_tfm (f : PrimitiveBound) (g : SmoothingLimit.smoothlimit_grh)
    (hL : 21 ≤ log N) (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q)
    (hh : Deletion N z q) [NeZero d] (χ : DirichletCharacter ℂ d) :
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
        centerTerm N χ.conductor‖ ≤
      √N * (0.4583*log χ.conductor + ChenLoghat.fee χ.primitiveCharacter + 0.001) := by
  rw [ChenLoghat.induced_star he]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw N) χ.primitiveCharacter) _).trans
  rw [mul_add]
  have h₀ := f g χ.primitiveCharacter_isPrimitive hL
  have e : centerTerm N χ.conductor =
      (if χ.conductor = 1 then Complex.ofReal ((N:ℝ)/6) else 0) := by
    by_cases hc : χ.conductor = 1 <;> simp [centerTerm,delta,hc]
  rw [e,add_comm (√(N:ℝ) * (0.4583 * log χ.conductor + ChenLoghat.fee χ.primitiveCharacter))]
  exact add_le_add (hh _) h₀
set_option maxHeartbeats 1200000 in
lemma bound_plain (f : PrimitiveBound) (g : SmoothingLimit.smoothlimit_grh)
    (hL : 21 ≤ log N) (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q)
    (hh : Deletion N z q) [NeZero d] :
    Band N d (ChenLoghat.starWeight N (starPrimes N z q)) ((N:ℝ)/6)
      (√N*(0.4583*log d + 0.074)) := by
  intro χ
  have heq : (@ite ℂ (χ = 1) (Classical.propDecidable _) (((N:ℝ)/6:ℝ):ℂ) 0) = centerTerm N χ.conductor := by
    by_cases h : χ = 1 <;>
      simp [h,centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one]
  rw [heq]
  apply (star_tfm f g hL he hh χ).trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level))
  unfold ChenLoghat.fee
  split_ifs <;> linarith only [hlog]
set_option maxHeartbeats 1200000 in
lemma bound_mean_fee [NeZero d] (χ : DirichletCharacter ℂ d) (h : 11 ≤ d) :
    0.4583*log χ.conductor + ChenLoghat.fee χ.primitiveCharacter + 0.001 ≤
      0.4583*log d - 0.37 - 0.062 * (χ.primitiveCharacter (-1)).re := by
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level))
  have hl : 2 ≤ log d := by
    rw [le_log_iff_exp_le (by positivity),show (2:ℝ) = 1+1 by norm_num,exp_add]
    have hd : (11:ℝ) ≤ d := by exact_mod_cast h
    nlinarith only [exp_one_lt_d9, exp_pos 1, hd]
  have h0 : χ.conductor = 1 → log (χ.conductor:ℝ) = 0 := fun hc => by simp [hc]
  unfold ChenLoghat.fee
  rcases χ.primitiveCharacter.even_or_odd with he|ho
  · rw [ite_eq_left he,show χ.primitiveCharacter (-1) = 1 from he,Complex.one_re]
    split
    · rename_i hc; linarith only [h0 hc,hl]
    · linarith only [hlog]
  · rw [ite_eq_right ho.not_even,show χ.primitiveCharacter (-1) = -1 from ho,Complex.neg_re,Complex.one_re]
    split
    · rename_i hc; linarith only [h0 hc,hl]
    · linarith only [hlog]
set_option maxHeartbeats 1200000 in
theorem bound_marked (f : PrimitiveBound) (g : SmoothingLimit.smoothlimit_grh)
    (hL : 21 ≤ log N) (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hh : Deletion N z q) [NeZero d] [NeZero m]
    (hm : 11 ≤ m) (hc : m.Coprime d) (hu : N.Coprime m) :
    Band N d (fun n => if m ∣ N-n then ChenLoghat.starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/m.totient) (√N*(0.4583*log ((m*d:ℕ):ℝ) - 0.37)) := by
  intro χ
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hd : 11 ≤ m*d := hm.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d))
  have hsum : (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ (-1)).re) = 0 := by
    simp_rw [at_neg]
    rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ (neg_ne (by omega : 2 < m)),
      zero_mul,Complex.zero_re]
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (hit (support he) hu hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  let A := 0.4583*log ((m*d:ℕ):ℝ) - 0.37
  apply le_trans (b:=∑ ψ : DirichletCharacter ℂ m, √N*(A - 0.062*(induced ψ χ (-1)).re))
  · refine sum_le_sum fun ψ _ => ?_
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans
    apply (star_tfm f g hL he hh (tensor ψ χ)).trans
    exact mul_le_mul_of_nonneg_left (bound_mean_fee _ hd) (sqrt_nonneg _)
  · rw [← mul_sum,sum_sub_distrib,← mul_sum,hsum,mul_zero,sub_zero,
      sum_const,card_univ,char_card,nsmul_eq_mul]
    exact (mul_left_comm _ _ _).le
end ChenLoghat
end
end

/- LoghatDelete -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open scoped Classical
variable {N q p : ℕ} {z : ℝ}
namespace Chain
private lemma small_exp : exp (38/16) < 11 := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num) h 8
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(38/16) = ↑(19:ℕ)*1 by norm_num,
    Real.exp_nat_mul] at hh
  have h' := hh.trans (pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2.719 by linarith only [exp_one_lt_d9]) 19)
  norm_num at h'
private lemma small_log : (∑ p ∈ ({2,3,5,7} : Finset ℕ), log p) ≤ 6 := by
  rw [← Real.log_prod (fun i hi => by simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> norm_num)]
  norm_num
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  calc
    _ ≤ (2.7:ℝ)^6 := by norm_num
    _ ≤ (exp 1)^6 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp 6 := by rw [← Real.exp_nat_mul]; norm_num
private lemma log_factors (hn : 0 < N) :
    (∑ p ∈ N.primeFactors, log p) ≤ log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
private lemma log_union (s t : Finset ℕ) :
    (∑ p ∈ s ∪ t, log p) ≤ (∑ p ∈ s, log p) + (∑ p ∈ t, log p) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => log_natCast_nonneg p)
lemma log_sum (hn : 0 < N) (hz : z ≤ exp (38/16)) (q : ℕ) :
    (∑ p ∈ starPrimes N z q, log p) ≤ 6 + log N + log q := by
  let s : Finset ℕ := {2,3,5,7}
  have hs : starPrimes N z q ⊆ s ∪ N.primeFactors ∪ {q} := by
    intro p hp
    obtain ⟨h,hr⟩ := (mem_starPrimes hn).mp hp
    simp only [mem_union,mem_singleton]
    rcases hr with hm|hd|he
    · left; left
      have hx : p < 11 := by exact_mod_cast lt_of_le_of_lt (hm.trans hz) small_exp
      unfold s
      interval_cases p <;> norm_num at *
    · exact Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨h,hd,hn.ne'⟩))
    · exact Or.inr he
  exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans
    ((log_union _ _).trans (add_le_add ((log_union _ _).trans
      (add_le_add small_log (log_factors hn))) (by rw [sum_singleton])))
lemma margin {L : ℝ} (hL : 21 ≤ L) :
    6 + L + L/3 + log 2 ≤ 0.001 * exp (L/2) := by
  have h₂ : (35000:ℝ) ≤ exp (21/2) := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (exp_pos _).le (show (2:ℕ) ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(21/2) = ↑(21:ℕ)*1 by norm_num,
      Real.exp_nat_mul] at ht
    have h' := lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num)
      (show 2.71 ≤ exp 1 by linarith only [exp_one_gt_d9]) 21) ht
    norm_num at h'
  have h₃ := mul_le_mul h₂ (add_one_le_exp ((L-21)/2)) (by linarith) (exp_pos _).le
  rw [← Real.exp_add, show 21/2+(L-21)/2=L/2 by ring] at h₃
  linarith only [hL,h₃,log_two_lt_d9]
end Chain
theorem star_delete (hN : 21 ≤ log N) (hz : z ≤ exp (38/16))
    (hq : log q ≤ log N / 3) {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
      transform N (raw N) χ‖ ≤ √N * 0.001 := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hN
    norm_num at hN
  have h := Chain.transform_cost hn (starPrimes N z q)
    (fun p hp => ((mem_starPrimes hn).mp hp).1) χ
  refine h.trans ?_
  have hm := Chain.margin hN
  rw [Real.exp_half,Real.exp_log (by positivity)] at hm
  linarith only [Chain.log_sum hn hz q,hm,hq]
end ChenLoghat
end
end

/- LoghatCheby -/
section
noncomputable section
namespace ChenLoghat
namespace Correction
open Real
variable {N : ℕ} {x : ℝ}
lemma large_root (hN : 21 ≤ log N) :
    33000 ≤ √N ∧ log N ≤ 0.001 * √N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hN
    norm_num at hN
  have h := Chain.margin hN
  rw [Real.exp_half,Real.exp_log (by positivity)] at h
  constructor <;> linarith only [h,hN,log_two_gt_d9]
private lemma four : log 4 ≤ 1.39 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  linarith only [log_two_lt_d9]
lemma psi_three (hx : 0 ≤ x) : Chebyshev.psi x ≤ 3*x := by
  by_cases hy : 1 ≤ x
  · have hp : 0 < x := by linarith
    have hle : log x ≤ 0.8 * √x := by
      have hl' := Real.log_le_sub_one_of_pos (show 0 < √x / 2.5 by positivity)
      have hu : log 2.5 ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr
        (by linarith only [exp_one_gt_d9])
      rw [Real.log_div (by positivity) (by norm_num), log_sqrt hx,
        show √x / 2.5 = 0.4 * √x by ring] at hl'
      linarith only [hu,hl']
    apply (Chebyshev.psi_le hy).trans
    linarith only [hx,mul_le_mul_of_nonneg_right four hx,
      mul_le_mul_of_nonneg_left hle (sqrt_nonneg x),sq_sqrt hx]
  · rw [Chebyshev.psi_eq_zero_of_le_one (by linarith)]
    positivity
lemma psi_small (hx : 28000 ≤ x) : Chebyshev.psi x ≤ 1.52*x := by
  have hx' : 0 < x := by linarith
  have hb : 165 ≤ √x := (le_sqrt (by norm_num) hx'.le).mpr (by linarith)
  have hc := log_le_sub_one_of_pos (show 0 < √x/128 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hx'.le] at hc
  have hd : log 128 ≤ 4.9 := by
    rw [show (128:ℝ)=2^7 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  have he : log x ≤ 0.065 * √x := by linarith only [hc,hd,hb]
  apply (Chebyshev.psi_le (by linarith only [hx])).trans
  linarith only [mul_le_mul_of_nonneg_left he (sqrt_nonneg x),sq_sqrt hx'.le,
    mul_le_mul_of_nonneg_right four hx'.le]
lemma third : log 30 ≤ 3.5 := by
  have h : (30:ℝ)^2 ≤ exp 7 := calc
    _ ≤ (2.7:ℝ)^7 := by norm_num
    _ ≤ (exp 1)^7 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp 7 := by rw [← exp_nat_mul]; norm_num
  have h' := (log_le_iff_le_exp (by positivity)).mpr h
  rw [log_pow] at h'
  push_cast at h'
  linarith only [h']
lemma fifth : log 300 ≤ 6 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  calc
    _ ≤ (2.7:ℝ)^6 := by norm_num
    _ ≤ (exp 1)^6 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp 6 := by rw [← exp_nat_mul]; norm_num
lemma high_power (hN : 21 ≤ log N) (hn : 0 < N) :
    Chebyshev.psi (3*(N:ℝ)/4) - Chebyshev.theta (3*(N:ℝ)/4) ≤ 1.428 * √N := by
  let y := 3*(N:ℝ)/4
  have hy : 0 < y := by unfold y; positivity
  have hp : 0 < (N:ℝ) := by positivity
  have hlog : log y ≤ log N :=
    log_le_log hy (by unfold y; linarith)
  have h₂ : Chebyshev.psi (y^(1/(↑(2:ℕ):ℝ))) ≤ 1.52 * (0.867 * √N) := by
    rw [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
    have hlow : 28000 ≤ √y := by
      have hrt := (large_root hN).1
      rw [le_sqrt (by norm_num) hp.le] at hrt
      rw [le_sqrt (by norm_num) hy.le]
      unfold y
      linarith
    have hhigh : √y ≤ 0.867 * √N := by
      rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt hp.le]
      unfold y
      linarith
    exact (psi_small hlow).trans (mul_le_mul_of_nonneg_left hhigh (by norm_num))
  have h₃ : Chebyshev.psi (y^(1/(↑(3:ℕ):ℝ))) ≤ 0.1 * √N := by
    have hs : 30 * y^(1/(↑(3:ℕ):ℝ)) ≤ √N := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity),log_rpow hy,log_sqrt hp.le]
      push_cast
      linarith only [hlog,hN,third]
    linarith only [hs,psi_three (by positivity : 0 ≤ y^(1/(↑(3:ℕ):ℝ)))]
  have h₅ : Chebyshev.psi (y^(1/(↑(5:ℕ):ℝ))) ≤ 0.01 * √N := by
    have hs : 300 * y^(1/(↑(5:ℕ):ℝ)) ≤ √N := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity),log_rpow hy,log_sqrt hp.le]
      push_cast
      linarith only [hlog,hN,fifth]
    linarith only [hs,psi_three (by positivity : 0 ≤ y^(1/(↑(5:ℕ):ℝ)))]
  change Chebyshev.psi y - Chebyshev.theta y ≤ _
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y,h₂,h₃,h₅,sqrt_nonneg (N:ℝ)]
end Correction
end ChenLoghat
end
end

/- LoghatCorrection -/
section
noncomputable section
namespace ChenLoghat
open Real Finset
open ArithmeticFunction hiding log
variable {N : ℕ}
namespace Correction
lemma raw_loss (hn : 0 < N) (n : ℕ) :
    raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0) ≤
      (if 0 < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime then 0.697 * vonMangoldt n else 0) +
      (if n ∣ N then 0.697 * vonMangoldt n else 0) := by
  have hp : 0 ≤ 0.697 * vonMangoldt n := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if 0 < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime then 0.697 * vonMangoldt n else 0) :=
    ite_nonneg hp le_rfl
  have hhi : 0 ≤ (if n ∣ N then 0.697 * vonMangoldt n else 0) := ite_nonneg hp le_rfl
  by_cases hc : n.Prime ∧ n.Coprime N
  · rw [ite_eq_left hc,raw,vonMangoldt_apply_prime hc.1,weight,sub_self]
    rw [← vonMangoldt_apply_prime hc.1]
    exact add_nonneg hlo hhi
  rw [ite_eq_right hc,sub_zero]
  by_cases hz : shape ((n:ℝ)/N) = 0
  · rw [raw,hz,mul_zero]
    exact add_nonneg hlo hhi
  have hs := shape_support hz
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at hs
  have ht : raw N n ≤ 0.697 * vonMangoldt n := by
    rw [raw,mul_comm]
    exact mul_le_mul_of_nonneg_right (shape_le_697 _) vonMangoldt_nonneg
  by_cases he : n.Prime
  · have hd : n ∣ N := by
      by_contra h
      exact hc ⟨he,he.coprime_iff_not_dvd.mpr h⟩
    rw [ite_eq_left hd]
    exact ht.trans (le_add_of_nonneg_left hlo)
  · have hn' : 0 < (N:ℝ) := by positivity
    have hpos : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
    have hle : n ≤ ⌊3*(N:ℝ)/4⌋₊ := Nat.le_floor (by linarith)
    rw [ite_eq_left (And.intro hpos (And.intro hle he))]
    exact ht.trans (le_add_of_nonneg_right hhi)
lemma power_cost (hn : 0 < N) (hN : 21 ≤ log N) :
    (∑ n ∈ (range N).filter (fun n => 0 < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime), vonMangoldt n)
      ≤ 1.428 * √N := by
  apply le_trans _ (high_power hN hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n ht
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,h₃⟩
end Correction
theorem raw_prime_unit (hN : 21 ≤ log N) :
    (∑ n ∈ range N, (raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0))) ≤ √N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hN
    norm_num at hN
  have hdiv : ∑ n ∈ (range N).filter (fun n => n ∣ N), vonMangoldt n ≤ log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro n ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  apply (sum_le_sum fun n _ => Correction.raw_loss hn n).trans
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [Correction.power_cost hn hN,hdiv,(Correction.large_root hN).2,sqrt_nonneg (N:ℝ)]
theorem raw_prime_sharp (hN : 21 ≤ log N) :
    (∑ n ∈ range N, (raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0))) ≤
      1.2 * √N := by
  linarith only [raw_prime_unit hN,sqrt_nonneg (N:ℝ)]
theorem raw_prime (hN : 21 ≤ log N) :
    (∑ n ∈ range N, (raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0))) ≤
      2 * √N := by
  linarith only [raw_prime_unit hN,sqrt_nonneg (N:ℝ)]
end ChenLoghat
end
end

/- LoghatDyadic -/
section
noncomputable section
namespace ChenLoghat.Correction
open Real Finset
lemma lcm_dyadic (m : ℕ) :
    Nat.lcmUpto (m+m) ∣ Nat.lcmUpto m * (m+m).choose m := by
  have hc : (m+m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) hc)]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hc,Finsupp.add_apply,
    Nat.factorization_lcmUpto (m+m) hp,Nat.factorization_lcmUpto m hp]
  by_cases he : Nat.log p (m+m) ≤ Nat.log p m
  · exact he.trans (Nat.le_add_right _ _)
  let e := Nat.log p (m+m)
  have he' : 0 < e := by unfold e; omega
  have hm : m ≠ 0 := by
    intro hz
    simp [hz] at he
  have hhi : p^e ≤ m+m := Nat.pow_log_le_self _ (by omega)
  have hlo : m < p^e := by
    by_contra! h
    exact he (Nat.le_log_of_pow_le hp.one_lt h)
  have hle : e-1 ≤ Nat.log p m := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hpow : 2*p^(e-1) ≤ p^e := calc
      _ ≤ p * p^(e-1) := Nat.mul_le_mul_right _ hp.two_le
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel he']
    omega
  have hpos : 0 < ((m+m).choose m).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply card_pos.mpr
    refine ⟨e,mem_filter.mpr ⟨mem_Ico.mpr ⟨he',Nat.lt_succ_self _⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt hlo]
    exact hhi
  change e ≤ _
  omega
lemma psi_dyadic (m : ℕ) :
    Chebyshev.psi (↑(m+m:ℕ)) - Chebyshev.psi (m:ℝ) ≤ 2*(m:ℝ)*log 2 := by
  have hm := Nat.lcmUpto_pos m
  have hp := Nat.lcmUpto_pos (m+m)
  have hc : 0 < (m+m).choose m := Nat.choose_pos (by omega)
  have hd := (Nat.le_of_dvd (Nat.mul_pos hm hc) (lcm_dyadic m)).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (m+m) m))
  rw [Chebyshev.psi_eq_log_lcmUpto,Chebyshev.psi_eq_log_lcmUpto]
  have hh := Real.log_le_log (by positivity : 0 < (Nat.lcmUpto (m+m):ℝ))
    (show (Nat.lcmUpto (m+m):ℝ) ≤ Nat.lcmUpto m * (2:ℝ)^(m+m) by exact_mod_cast hd)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_add] at hh
  linarith only [hh]
lemma psi_between {N : ℕ} (hN : 21 ≤ log N) :
    Chebyshev.psi (√(3*(N:ℝ)/4)) - Chebyshev.psi (√((N:ℝ)/4)) ≤ 0.603 * √N := by
  let m := ⌊0.434 * √N⌋₊
  have hl := (large_root hN).1
  have hm : (m:ℝ) ≤ 0.434 * √N := Nat.floor_le (by positivity)
  have hm' : 0.434 * √N < m+1 := Nat.lt_floor_add_one _
  have hi : √(3*(N:ℝ)/4) ≤ ↑(m+m:ℕ) := by
    have hh : √(3*(N:ℝ)/4) ≤ 0.867 * √N := by
      rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) N]
    rw [Nat.cast_add]
    linarith only [hh,hm',hl]
  have lo : (m:ℝ) ≤ √((N:ℝ)/4) := by
    rw [sqrt_div (by positivity),show √4 = (2:ℝ) by norm_num]
    linarith only [hm,hl]
  refine (sub_le_sub (Chebyshev.psi_mono hi) (Chebyshev.psi_mono lo)).trans ((psi_dyadic m).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m),hm,hl]
end ChenLoghat.Correction
end
end

/- LoghatHalfPower -/
section
noncomputable section
namespace ChenLoghat
open Real Finset
open ArithmeticFunction hiding log
variable {N : ℕ}
namespace Correction
lemma clipped (hN : 21 ≤ log N) (hn : 0 < N) :
    Chebyshev.psi (3*(N:ℝ)/4) - Chebyshev.theta (3*(N:ℝ)/4) -
    (Chebyshev.psi ((N:ℝ)/4) - Chebyshev.theta ((N:ℝ)/4)) ≤ 0.713 * √N := by
  let y := 3*(N:ℝ)/4
  have hy : 0 < y := by unfold y; positivity
  have hp : 0 < (N:ℝ) := by positivity
  have hlog : log y ≤ log N :=
    log_le_log hy (by unfold y; linarith)
  have h₃ : Chebyshev.psi (y^(1/(↑(3:ℕ):ℝ))) ≤ 0.1 * √N := by
    have hs : 30 * y^(1/(↑(3:ℕ):ℝ)) ≤ √N := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity),log_rpow hy,log_sqrt hp.le]
      push_cast
      linarith only [hlog,hN,third]
    linarith only [hs,psi_three (by positivity : 0 ≤ y^(1/(↑(3:ℕ):ℝ)))]
  have h₅ : Chebyshev.psi (y^(1/(↑(5:ℕ):ℝ))) ≤ 0.01 * √N := by
    have hs : 300 * y^(1/(↑(5:ℕ):ℝ)) ≤ √N := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity),log_rpow hy,log_sqrt hp.le]
      push_cast
      linarith only [hlog,hN,fifth]
    linarith only [hs,psi_three (by positivity : 0 ≤ y^(1/(↑(5:ℕ):ℝ)))]
  have h₂ := psi_between hN
  have h₁ := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi (show 0 ≤ (N:ℝ)/4 by positivity)
  have hb := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← sqrt_eq_rpow] at h₁ hb
  rw [show (3:ℝ)⁻¹ = 1/(↑(3:ℕ):ℝ) by norm_num,
      show (5:ℝ)⁻¹ = 1/(↑(5:ℕ):ℝ) by norm_num] at hb
  change Chebyshev.psi (√y) - _ ≤ _ at h₂
  change Chebyshev.psi y - Chebyshev.theta y - _ ≤ _
  linarith only [h₂,h₃,h₅,h₁,hb,
    Chebyshev.psi_nonneg (((N:ℝ)/4)^((3:ℝ)⁻¹)),
    Chebyshev.psi_nonneg (((N:ℝ)/4)^((7:ℝ)⁻¹))]
lemma clipped_loss (hn : 0 < N) (n : ℕ) :
    raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0) ≤
      (if ⌊(N:ℝ)/4⌋₊ < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime then 0.697 * vonMangoldt n else 0) +
      (if n ∣ N then 0.697 * vonMangoldt n else 0) := by
  have hp : 0 ≤ 0.697 * vonMangoldt n := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if ⌊(N:ℝ)/4⌋₊ < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime then 0.697 * vonMangoldt n else 0) :=
    ite_nonneg hp le_rfl
  have hhi : 0 ≤ (if n ∣ N then 0.697 * vonMangoldt n else 0) := ite_nonneg hp le_rfl
  by_cases hc : n.Prime ∧ n.Coprime N
  · rw [ite_eq_left hc,raw,vonMangoldt_apply_prime hc.1,weight,sub_self]
    rw [← vonMangoldt_apply_prime hc.1]
    exact add_nonneg hlo hhi
  rw [ite_eq_right hc,sub_zero]
  by_cases hz : shape ((n:ℝ)/N) = 0
  · rw [raw,hz,mul_zero]
    exact add_nonneg hlo hhi
  have hs := shape_support hz
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at hs
  have ht : raw N n ≤ 0.697 * vonMangoldt n := by
    rw [raw,mul_comm]
    exact mul_le_mul_of_nonneg_right (shape_le_697 _) vonMangoldt_nonneg
  by_cases he : n.Prime
  · have hd : n ∣ N := by
      by_contra h
      exact hc ⟨he,he.coprime_iff_not_dvd.mpr h⟩
    rw [ite_eq_left hd]
    exact ht.trans (le_add_of_nonneg_left hlo)
  · have hn' : 0 < (N:ℝ) := by positivity
    have hpos : ⌊(N:ℝ)/4⌋₊ < n := by
      have hf : (↑⌊(N:ℝ)/4⌋₊:ℝ) ≤ (N:ℝ)/4 := Nat.floor_le (by positivity)
      exact_mod_cast (show (↑⌊(N:ℝ)/4⌋₊:ℝ) < (n:ℝ) by linarith)
    have hle : n ≤ ⌊3*(N:ℝ)/4⌋₊ := Nat.le_floor (by linarith)
    rw [ite_eq_left (And.intro hpos (And.intro hle he))]
    exact ht.trans (le_add_of_nonneg_right hhi)
lemma clipped_power_cost (hn : 0 < N) (hN : 21 ≤ log N) :
    (∑ n ∈ (range N).filter (fun n => ⌊(N:ℝ)/4⌋₊ < n ∧ n ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬n.Prime), vonMangoldt n)
      ≤ 0.713 * √N := by
  apply le_trans _ (clipped hN hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hs : ((Ioc 0 ⌊(N:ℝ)/4⌋₊).filter fun n => ¬n.Prime) ⊆
      ((Ioc 0 ⌊3*(N:ℝ)/4⌋₊).filter fun n => ¬n.Prime) := by
    intro i hi
    obtain ⟨ha,hp⟩ := mem_filter.mp hi
    obtain ⟨hu,hv⟩ := mem_Ioc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,hv.trans
      (Nat.floor_mono (by linarith only [Nat.cast_nonneg (α:=ℝ) N]))⟩,hp⟩
  rw [← sum_sdiff_eq_sub hs]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n ht
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp ht
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₂⟩,h₃⟩,?_⟩
  intro he
  exact h₁.not_ge (mem_Ioc.mp (mem_filter.mp he).1).2
end Correction
theorem raw_prime_half (hN : 21 ≤ log N) :
    (∑ n ∈ range N, (raw N n - (if n.Prime ∧ n.Coprime N then weight N n else 0))) ≤ 0.5 * √N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hN
    norm_num at hN
  have hdiv : ∑ n ∈ (range N).filter (fun n => n ∣ N), vonMangoldt n ≤ log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro n ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  apply (sum_le_sum fun n _ => Correction.clipped_loss hn n).trans
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [Correction.clipped_power_cost hn hN,hdiv,(Correction.large_root hN).2,sqrt_nonneg (N:ℝ)]
end ChenLoghat
end
end

/- LoghatDeletePrice -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open ArithmeticFunction hiding log
open scoped Classical
variable {N p q : ℕ} {z : ℝ}
namespace Chain
lemma scaled_cost (hn : 0 < N) (hp : p.Prime) :
    (∑ n ∈ range N, if n.minFac = p then raw N n else 0) ≤
      0.697 * (log p + (if p = 2 then log 2 else 0)) := by
  calc
    _ = ∑ n ∈ pieces N p, raw N n := by
      rw [pieces,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : raw N n = 0 <;> simp [h]
    _ ≤ ∑ _n ∈ pieces N p, 0.697 * log p := by
      apply sum_le_sum
      intro n ht
      obtain ⟨_,he,hm,_⟩ := info hn ht
      rw [raw,vonMangoldt_apply,ite_eq_left hm,he,mul_comm]
      exact mul_le_mul_of_nonneg_right (shape_le_697 _) (log_natCast_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (count hn hp))
        (log_natCast_nonneg p)
      by_cases h : p = 2 <;> simp [h] at hb ⊢ <;> linarith
lemma scaled_transform {f : ℕ} (hn : 0 < N) (E : Finset ℕ) (he : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N E) χ - transform N (raw N) χ‖ ≤
      0.697 * ((∑ p ∈ E, log p) + log 2) := by
  calc
    _ ≤ ∑ p ∈ E, ∑ n ∈ range N, if n.minFac = p then raw N n else 0 := by
      unfold transform
      rw [← sum_sub_distrib,sum_comm (s:=E)]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun n _ => ?_
      rw [sum_ite_eq,ChenLoghat.starWeight]
      by_cases h : n.minFac ∈ E
      · rw [ite_eq_left h,ite_eq_left h,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (raw_ge_zero N n)]
        exact mul_le_of_le_one_right (raw_ge_zero N n) (χ.norm_le_one _)
      · simp [h]
    _ ≤ ∑ p ∈ E, 0.697 * (log p + (if p = 2 then log 2 else 0)) :=
      sum_le_sum fun p h => scaled_cost hn (he p h)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_ite_eq']
      split <;> linarith only [log_two_gt_d9]
private lemma log_factors_price (hn : 0 < N) :
    (∑ p ∈ N.primeFactors, log p) ≤ log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
private lemma log_union_price (s t : Finset ℕ) :
    (∑ p ∈ s ∪ t, log p) ≤ (∑ p ∈ s, log p) + (∑ p ∈ t, log p) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => log_natCast_nonneg p)
lemma log_sum_wide (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hz : z ≤ t) (q : ℕ) :
    (∑ p ∈ starPrimes N z q, log p) ≤ 1.39*t + log N + log q := by
  let s : Finset ℕ := (Ioc 0 ⌊t⌋₊).filter Nat.Prime
  have hsmall : (∑ p ∈ s, log p) ≤ 1.39*t := by
    apply (Chebyshev.theta_le_log4_mul_x ht).trans
    apply mul_le_mul_of_nonneg_right _ ht
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  have hs : starPrimes N z q ⊆ s ∪ N.primeFactors ∪ {q} := by
    intro p hp
    obtain ⟨h,hr⟩ := (mem_starPrimes hn).mp hp
    simp only [mem_union,mem_singleton]
    rcases hr with hm|hd|he
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor (hm.trans hz)⟩,h⟩))
    · exact Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨h,hd,hn.ne'⟩))
    · exact Or.inr he
  exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans
    ((log_union_price _ _).trans (add_le_add ((log_union_price _ _).trans
      (add_le_add hsmall (log_factors_price hn))) (by rw [sum_singleton])))
end Chain
theorem star_delete_price (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hz : z ≤ t)
    {f : ℕ} (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
      transform N (raw N) χ‖ ≤ 0.697 * (1.39*t + log N + log q + log 2) := by
  refine (Chain.scaled_transform hn _ (fun p hp => ((mem_starPrimes hn).mp hp).1) χ).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (Chain.log_sum_wide hn ht hz q) le_rfl) (by norm_num)
end ChenLoghat
end
end

/- LoghatWideDelete -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows.Quadratic
open Real
variable {N q : ℕ} {z : ℝ}
namespace Chain
private lemma cap_exp : exp (21/8) < 14 := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num) h 8
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(21/8) = ↑(21:ℕ)*1 by norm_num,
    Real.exp_nat_mul] at hh
  have h' := hh.trans (pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2.719 by linarith only [exp_one_lt_d9]) 21)
  norm_num at h'
lemma wide_margin {L : ℝ} (hL : 21 ≤ L) :
    0.697*(1.39*exp (L/8) + L + L/2 + log 2) ≤
      0.001 * exp (L/2) * exp (-(3*(L-21)/8)) := by
  have h₂ : (36200:ℝ) ≤ exp (21/2) := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (exp_pos _).le (show (2:ℕ) ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(21/2) = ↑(21:ℕ)*1 by norm_num,
      Real.exp_nat_mul] at ht
    have h' := lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num)
      (show 2.718 ≤ exp 1 by linarith only [exp_one_gt_d9]) 21) ht
    norm_num at h'
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos ((L-21)/8)).le
  rw [← Real.exp_add,show 21/2 + (L-21)/8 = L/2 + -(3*(L-21)/8) by ring,
    Real.exp_add] at h₃
  have h₄ := mul_le_mul_of_nonneg_right cap_exp.le (exp_pos ((L-21)/8)).le
  rw [← Real.exp_add,show 21/8 + (L-21)/8 = L/8 by ring] at h₄
  linarith only [h₃,h₄,add_one_le_exp ((L-21)/8),log_two_lt_d9,hL]
end Chain
theorem star_delete_decay (hN : 21 ≤ log N) (hz : z ≤ exp (log N / 8))
    (hq : log q ≤ log N / 2) {f : ℕ} (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
      transform N (raw N) χ‖ ≤ √N * (0.001 * exp (-(3*(log N-21)/8))) := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hN
    norm_num at hN
  have hm := Chain.wide_margin hN
  rw [Real.exp_half,Real.exp_log (by positivity)] at hm
  apply (star_delete_price (q:=q) hn (exp_pos _).le hz χ).trans
  linarith only [hm,hq]
theorem star_delete_wide (hN : 21 ≤ log N) (hz : z ≤ exp (log N / 8))
    (hq : log q ≤ log N / 2) {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N (starPrimes N z q)) χ -
      transform N (raw N) χ‖ ≤ √N * 0.001 := by
  apply (star_delete_decay hN hz hq χ).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
    (exp_le_one_iff.mpr (by linarith))) (by positivity)
end ChenLoghat
end
end

/- Tent -/
section
noncomputable section
namespace ChenTent
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
def piece (R t : ℕ) : ℝ := if t < R then kernel R t else 0
def tent (X t : ℕ) : ℝ := piece X t - 8 * piece (2*X) t + 9 * piece (3*X) t
lemma tent_zero (hx : 0 < X) (hn : n ≤ X ∨ 3*X ≤ n) : tent X n = 0 := by
  have hp : (0:ℝ) < X := by positivity
  rcases hn with hn|hn
  · rcases lt_or_eq_of_le hn with h|rfl
    · simp only [tent, piece, h, ite_true, show n < 2*X by omega, show n < 3*X by omega,
        kernel, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    · simp only [tent, piece, lt_self_iff_false, ite_false, show n < 2*n by omega,
        show n < 3*n by omega, ite_true, kernel, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
  · simp [tent, piece, show ¬n<X by omega, show ¬n<2*X by omega, show ¬n<3*X by omega]
lemma tent_left (hx : 0 < X) (h : X ≤ n) (h' : n < 2*X) :
    tent X n = ((n:ℝ)/X) * ((n:ℝ)/X - 1) := by
  have hp : (0:ℝ) < X := by positivity
  simp only [tent, piece, not_lt.mpr h, ite_false, h', show n < 3*X by omega, ite_true,
    kernel, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring
lemma tent_right (hx : 0 < X) (h : 2*X ≤ n) (h' : n < 3*X) :
    tent X n = ((n:ℝ)/X) * (3 - (n:ℝ)/X) := by
  have hp : (0:ℝ) < X := by positivity
  simp only [tent, piece, not_lt.mpr h, show ¬n<X by omega, ite_false, h', ite_true,
    kernel, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring
lemma tent_bounds (hx : 0 < X) (n : ℕ) : 0 ≤ tent X n ∧ tent X n ≤ 2 := by
  have hp : (0:ℝ) < X := by positivity
  by_cases he : n ≤ X ∨ 3*X ≤ n
  · rw [tent_zero hx he]
    norm_num
  have hn : X < n := by omega
  have hn' : n < 3*X := by omega
  have hl : 1 ≤ (n:ℝ)/X := (one_le_div hp).mpr (by exact_mod_cast hn.le)
  have hu : (n:ℝ)/X ≤ 3 := (div_le_iff₀ hp).mpr (by exact_mod_cast hn'.le)
  rcases lt_or_ge n (2*X) with h|h
  · have h₂ : (n:ℝ)/X ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast h.le)
    rw [tent_left hx hn.le h]
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hl), ?_⟩
    nlinarith only [h₂, hl]
  · have h₂ : 2 ≤ (n:ℝ)/X := (le_div_iff₀ hp).mpr (by exact_mod_cast h)
    rw [tent_right hx h hn']
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu), ?_⟩
    nlinarith only [h₂, sq_nonneg ((n:ℝ)/X-2)]
lemma tent_support (hx : 0 < X) (ht : tent X n ≠ 0) : X < n ∧ n < 3*X := by
  have ho : ¬ (n ≤ X ∨ 3*X ≤ n) := fun h => ht (tent_zero hx h)
  omega
lemma in_central (hn : 4 ≤ N) (ht : tent (N/4) n ≠ 0) :
    n < N ∧ N ≤ 4*n ∧ 4*n ≤ 3*N := by
  have := tent_support (by omega) ht
  omega
def raw (X n : ℕ) : ℝ := vonMangoldt n * tent X n
def clean (N X n : ℕ) : ℝ := if n.Prime ∧ n.Coprime N then raw X n else 0
lemma piece_sum (hn : X ≤ N) (χ : DirichletCharacter ℂ f) :
    (∑ t ∈ range N, ((vonMangoldt t * piece X t : ℝ) : ℂ) * χ t) = Q X χ := by
  have h : range X ⊆ range N := range_mono hn
  rw [← sum_subset h (fun t _ ht => by simp [piece, mt mem_range.mpr ht])]
  exact sum_congr rfl fun t ht => by simp [piece, mem_range.mp ht, vonWeight]
lemma raw_transform (hn : 3*X ≤ N) (χ : DirichletCharacter ℂ f) :
    transform N (raw X) χ = Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ := by
  rw [← piece_sum (by omega : X ≤ N), ← piece_sum (by omega : 2*X ≤ N), ← piece_sum hn,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold raw tent
  push_cast
  ring
lemma clean_nonneg (hx : 0 < X) (N t : ℕ) : 0 ≤ clean N X t := by
  unfold clean raw
  split
  · exact mul_nonneg vonMangoldt_nonneg (tent_bounds hx t).1
  · exact le_rfl
lemma clean_support (hn : 4 ≤ N) (ht : clean N (N/4) n ≠ 0) :
    n.Prime ∧ n.Coprime N ∧ n < N ∧ N ≤ 4*n ∧ 4*n ≤ 3*N := by
  by_cases h : n.Prime ∧ n.Coprime N
  · refine ⟨h.1,h.2,in_central hn ?_⟩
    intro hz
    exact ht (by simp [clean, raw, hz])
  · exact (ht (by simp [clean,h])).elim
end ChenTent
end
end

/- Spectrum -/
section
noncomputable section
namespace ChenTent
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
lemma lines : GRH :=
  ⟨(fun s hs h1 hz => LFunction_eq_zero_re 1 (1 : DirichletCharacter ℂ 1) s hs h1
    (by rwa [DirichletCharacter.LFunction_modOne_eq])),
    (fun f _ χ _ _ s hs h1 hz => LFunction_eq_zero_re f χ s hs h1 hz)⟩
lemma log_large (hx : 25000 ≤ X) : 10 ≤ Real.log X := by
  have hx' : (25000:ℝ) ≤ X := by exact_mod_cast hx
  apply (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < X)).mpr
  rw [show (10:ℝ) = (↑(10:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 2.72 by linarith only [Real.exp_one_lt_d9]) 10).trans
    (by norm_num; linarith)
lemma sqrt_large (hx : 25000 ≤ X) : 150 ≤ √X := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  exact le_trans (by norm_num : (150:ℝ)^2 ≤ 25000) (by exact_mod_cast hx)
lemma primitive_cut [NeZero f] (hx : 25000 ≤ X) (hf : (f:ℝ) ≤ √X)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖Q X χ - centerTerm X f‖ ≤ (1/4) * √X * Real.log X := by
  have hx' : 0 < X := by omega
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx'
  have h0 : 0 < (f:ℝ) := by exact_mod_cast NeZero.pos f
  have hl := log_large hx
  have hs := sqrt_large hx
  have hl' := Real.log_le_log h0 hf
  rw [Real.log_sqrt (by positivity)] at hl'
  have hc : C f ≤ 0.19 * Real.log X := by
    unfold C eta delta
    split <;> linarith only [hl,hl']
  have hg : (Real.log f + 70) * (X:ℝ)^(-(1/4:ℝ)) ≤ Real.log f + 70 :=
    mul_le_of_le_one_right (by linarith only [Real.log_natCast_nonneg f])
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
  apply (lines.quadratic hx' hp).trans
  linarith only [hl, hl', hg, mul_le_mul_of_nonneg_left hc (sqrt_nonneg (X:ℝ)),
    mul_le_mul_of_nonneg_right hs (Real.log_natCast_nonneg X)]
lemma primitive_upper [NeZero f] (hx : 25000 ≤ X) (hxn : X ≤ N) (hf : (f:ℝ) ≤ √X)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖Q X χ - centerTerm X f‖ ≤ (1/4) * √N * Real.log N := by
  have hx' : 0 < X := by omega
  apply (primitive_cut hx hf hp).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hxn)) (by norm_num))
    (Real.log_le_log (by positivity) (by exact_mod_cast hxn))
    (Real.log_natCast_nonneg X) (by positivity)
def center (X f : ℕ) : ℂ := if f = 1 then 2 * (X : ℂ) else 0
lemma center_eq (X f : ℕ) :
    center X f = centerTerm X f - 8 * centerTerm (2*X) f + 9 * centerTerm (3*X) f := by
  unfold center centerTerm delta
  push_cast
  split <;> push_cast <;> ring
lemma raw_bound [NeZero f] (hx : 25000 ≤ X) (hn : 3*X ≤ N) (hf : (f:ℝ) ≤ √X)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖transform N (raw X) χ - center X f‖ ≤ (9/2) * √N * Real.log N := by
  have h1 := primitive_upper hx (by omega : X ≤ N) hf hp
  have h2 := primitive_upper (by omega : 25000 ≤ 2*X) (by omega : 2*X ≤ N)
    (hf.trans (Real.sqrt_le_sqrt (by exact_mod_cast (show X ≤ 2*X by omega)))) hp
  have h3 := primitive_upper (by omega : 25000 ≤ 3*X) hn
    (hf.trans (Real.sqrt_le_sqrt (by exact_mod_cast (show X ≤ 3*X by omega)))) hp
  rw [raw_transform hn,center_eq,
    show Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ -
      (centerTerm X f - 8 * centerTerm (2*X) f + 9 * centerTerm (3*X) f) =
      (Q X χ - centerTerm X f) - 8 * (Q (2*X) χ - centerTerm (2*X) f) +
        9 * (Q (3*X) χ - centerTerm (3*X) f) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul, norm_mul]
  norm_num
  linarith only [h1,h2,h3]
end ChenTent
end
end

/- LoghatLadder -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
set_option maxHeartbeats 1200000 in
def Z₀ : ℝ := exp (38/16)
set_option maxHeartbeats 1200000 in
def theta (N m q : ℕ) (z : ℝ) (n : ℕ) :=
  if m ∣ N-n then ChenLoghat.starWeight N (starPrimes N z q) n else 0
set_option maxHeartbeats 1200000 in
def tower (N m q : ℕ) (z : ℝ) (I : List ℕ) :=
  ∑ n ∈ range N, masked N I (theta N m q z) n
set_option maxHeartbeats 1200000 in
structure Uniform (N m q : ℕ) (z c : ℝ) : Prop where
  pos : 0 ≤ 0.4583*log m + c
  estimate : ∀ d : ℕ, ∀ [NeZero d], m.Coprime d →
    (∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) →
    Band N d (theta N m q z) ((N:ℝ)/6/m.totient)
      (√N*(0.4583*log ((m*d:ℕ):ℝ) + c))
set_option maxHeartbeats 1200000 in
theorem unused_plain (hL : 21 ≤ log N) (hz : z ≤ Z₀) :
    Uniform N 1 1 z 0.074 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ he
  have h₀ : Deletion N z 1 :=
    fun χ => ChenLoghat.star_delete hL hz (by rw [Nat.cast_one,log_one]; linarith) χ
  have hw : theta N 1 1 z = ChenLoghat.starWeight N (starPrimes N z 1) := by
    ext n; simp [theta]
  rw [hw,one_mul,Nat.totient_one,Nat.cast_one,div_one]
  exact bound_plain primitive ChenTent.lines.complete hL he h₀
set_option maxHeartbeats 1200000 in
theorem unused_marked (hL : 21 ≤ log N) (hz : z ≤ Z₀)
    (hp : q.Prime) (hq : 11 ≤ q) (ha : log q ≤ log N/3)
    (he : m=q ∨ m=q^2) (hu : N.Coprime m) : Uniform N m q z (-0.37) := by
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  have : NeZero m := ⟨by omega⟩
  have h₀ : Deletion N z q := fun χ => ChenLoghat.star_delete hL hz ha χ
  have h₁ : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [exp_one_lt_d9,show (11:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨by linarith,?_⟩
  intro d inst hc hd
  have he' : ∀ p, p.Prime → p ∣ m*d → p ∈ starPrimes N z q := by
    intro p hpr hv
    rcases hpr.dvd_mul.mp hv with h|h
    · have h' : p ∣ q := by
        rcases he with e|e <;> rw [e] at h
        · exact h
        · exact hpr.dvd_of_dvd_pow h
      have hh := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h'
      exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr hh,hpr⟩)
    · exact hd p hpr h
  rw [← sub_eq_add_neg]
  exact bound_marked primitive ChenTent.lines.complete hL he' h₀ hm hc hu
set_option maxHeartbeats 1200000 in
theorem tower_bound (h : Uniform N m q z c) (hm : 0 < m)
    (hI : I.Nodup) (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : m.Coprime I.prod) :
    |tower N m q z I - prob N I * ((N:ℝ)/6/m.totient)| ≤
      2^I.length * v I * (√N*(0.4583*log m+c) + √N*0.4583*log I.prod/2) := by
  have hd : ∀ p, Nat.Prime p → p ∣ I.prod → p ∈ starPrimes N z q := by
    intro p hpr ht
    have hs := (hp p (prime_of_list_dvd hpr (fun a h => (hp a h).1) ht)).2.2
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hs)),hpr⟩))
  have hsup : Support N (I.prod*1) (theta N m q z) := by
    rw [mul_one]
    intro n hn hw
    exact support hd n hn (fun e => hw (by simp [theta,e]))
  have hi := list_primes_pos (fun a h => (hp a h).1)
  have hb : Band N 1 (masked N I (theta N m q z)) (prob N I*((N:ℝ)/6/m.totient))
      (2^I.length * v I * (√N*(0.4583*log m+c) + √N*0.4583*log I.prod/2)) := by
    apply Band.ladder hI (fun p hv => ⟨(hp p hv).1,(hp p hv).2.1,Nat.coprime_one_right _⟩)
      (mul_nonneg (sqrt_nonneg _) h.pos) (by positivity) _ hsup
    intro d ht
    rw [mul_one]
    have hpos := Nat.pos_of_dvd_of_pos ht hi
    have : NeZero d := ⟨hpos.ne'⟩
    apply (h.estimate d (hc.of_dvd_right ht) (fun p hv hg => hd p hv (hg.trans ht))).widen
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  have hh := hb.ap_bound (Nat.coprime_one_right N)
  simpa [tower,ap] using hh
end ChenLoghat
end
end

/- LoghatMasks -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
set_option maxHeartbeats 1200000 in
theorem cut_size : 10 ≤ Z₀ ∧ Z₀ < 11 := by
  have a := Finite.log_bound (a:=38) (b:=16) (x:=10) (by decide) (by decide) (by decide +kernel)
  have b := Ordered.Shift.log_lower (x:=(11:ℝ)/8) (by norm_num)
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow] at b
  unfold Z₀
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<10)).mp (by linarith only [a])
  · rw [←lt_log_iff_exp_lt (by norm_num)]
    norm_num only [Nat.cast_ofNat] at b
    linarith only [b,Real.log_two_gt_d9]
set_option maxHeartbeats 1200000 in
def maskList : ℕ → List ℕ
  | 0 => [3]
  | 1 => [5,3]
  | _ => [7,5,3]
set_option maxHeartbeats 1200000 in
lemma mask_eq : maskList 2 = [7,5,3] := rfl
set_option maxHeartbeats 1200000 in
lemma exact_mask (p : ℕ) :
    p ∈ maskList 2 ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ Z₀ := by
  obtain ⟨a,b⟩ := cut_size
  rw [mask_eq]
  constructor
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> norm_num <;> linarith
  · rintro ⟨hp,hl,hu⟩
    have hu' : p < 11 := by exact_mod_cast hu.trans_lt b
    interval_cases p <;> norm_num at *
set_option maxHeartbeats 1200000 in
theorem mask_ok (i : ℕ) : (maskList i).Nodup ∧
    (∀ p ∈ maskList i, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ Z₀) := by
  have e : maskList i ⊆ maskList 2 := by
    cases i with
    | zero => simp [maskList]
    | succ i => cases i <;> simp [maskList]
  refine ⟨?_,fun p hp => (exact_mask p).mp (e hp)⟩
  cases i with
  | zero => decide
  | succ i => cases i <;> simp [maskList]
set_option maxHeartbeats 1200000 in
lemma prob_full (N : ℕ) : prob N (maskList 2) = V N Z₀ := by
  have h := Finite.Micro.reference_value (N:=N) (q:=1) (mask_ok 2).1 exact_mask
  simpa [Finite.Micro.primeReference,prob] using h
set_option maxHeartbeats 1200000 in
lemma v_full : v (maskList 2) = 5/16 := by norm_num [maskList,v,g]
set_option maxHeartbeats 1200000 in
lemma density (N : ℕ) : 5/16 ≤ V N Z₀ := by
  rw [← prob_full,← v_full]
  exact (prob_range (N:=N) (mask_ok 2).1 (fun p hp => ((mask_ok 2).2 p hp).2.1)).1
set_option maxHeartbeats 1200000 in
lemma prob_sub (N i : ℕ) : prob N (maskList i) * (5/16) ≤ V N Z₀ * v (maskList i) := by
  rw [← prob_full]
  have h5 : prob N [5,3] = (if 5 ∣ N then 1 else 1-g 5)*prob N [3] := prob_cons (by decide)
  have h7 : prob N [7,5,3] = (if 7 ∣ N then 1 else 1-g 7)*prob N [5,3] := prob_cons (by decide)
  have h3 : v [3] ≤ prob N [3] :=
    (prob_range (N:=N) (I:=[3]) (by decide) (by simp)).1
  cases i with
  | zero =>
    simp only [maskList,h7,h5]
    split_ifs <;> norm_num [v,g] at * <;> linarith
  | succ i =>
    cases i with
    | zero =>
      simp only [maskList,h7,h5]
      split_ifs <;> norm_num [v,g] at * <;> linarith
    | succ i =>
      change prob N (maskList 2) * (5/16) ≤ prob N (maskList 2) * v (maskList 2)
      rw [v_full]
end ChenLoghat
end
end

/- LoghatObserve -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
set_option maxHeartbeats 1200000 in
lemma seen (hn : n < N) :
    0 ≤ masked N I (theta N m q z) n ∧ masked N I (theta N m q z) n ≤ raw N n := by
  rw [masked, mask_value _ hn]
  unfold theta ChenLoghat.starWeight
  have h := raw_ge_zero N n
  split_ifs <;> simp [h]
set_option maxHeartbeats 1200000 in
theorem prime_upper (hqm : q ∣ m) (i : ℕ) :
    hS N Z₀ m ≤ tower N m q Z₀ (maskList i) := by
  unfold hS tower
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show rows .first N Z₀ ⊆ range N from filter_subset _ _)
    (fun _ hn _ => (seen (mem_range.mp hn)).1))
  apply sum_le_sum
  intro n ht
  obtain ⟨hn,hp,hc,hs,_,hr⟩ := mem_rows.mp ht
  split
  · rename_i hm
    have hmask : ∀ p ∈ maskList i, p ∣ N ∨ ¬ p ∣ N-n := by
      intro p hh
      obtain ⟨hpr,_,hz⟩ := (mask_ok i).2 p hh
      exact Or.inr fun h => (hr p (hpr.mem_primeFactors h (by omega))).not_ge hz
    have hd : ¬ n ∣ N := fun h => hp.not_dvd_one (by
      rw [←hc.gcd_eq_one];exact Nat.dvd_gcd (dvd_refl _) h)
    have hx : n.minFac ∉ starPrimes N Z₀ q := by
      rw [hp.minFac_eq,mem_starPrimes (by omega : 0 < N)]
      rintro ⟨_,ha|ha|ha⟩
      · have h : (53:ℝ) < n := by exact_mod_cast hs rfl
        linarith only [ha,cut_size.2,h]
      · exact hd ha
      · apply hd
        exact (Nat.dvd_sub_iff_left hn.le (dvd_refl _)).mp ((dvd_of_eq ha).trans (hqm.trans hm))
    rw [masked,mask_value _ hn,ite_eq_left hmask,mul_one,theta,ite_eq_left hm,
      ChenLoghat.starWeight,ite_eq_right hx,raw,ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact le_rfl
  · exact (seen hn).1
set_option maxHeartbeats 1200000 in
theorem keep_prime (he : Even N) (hn : 216 ≤ N)
    (ht : n < N) (hp : n.Prime) (hc : n.Coprime N)
    (ha : masked N (maskList 2) (theta N 1 1 Z₀) n ≠ 0) :
    n ∈ rows .first N Z₀ := by
  rw [masked, mask_value _ ht] at ha
  have hx : theta N 1 1 Z₀ n ≠ 0 := left_ne_zero_of_mul ha
  have hw : raw N n ≠ 0 := by
    intro hz; simp [theta,ChenLoghat.starWeight,hz] at hx
  have hh : ChenLoghat.weight N n ≠ 0 := by
    rw [raw,ArithmeticFunction.vonMangoldt_apply_prime hp] at hw
    exact hw
  have hs := weight_support hh
  have hmask : ∀ p ∈ maskList 2, p ∣ N ∨ ¬ p ∣ N-n := by
    by_contra hm; rw [ite_eq_right hm,mul_zero] at ha; exact ha rfl
  refine mem_rows.mpr ⟨ht,hp,hc,fun _ => by omega,fun _ => by omega,?_⟩
  intro p h
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hnd : ¬p ∣ N := by
    intro hn'
    have hd' := (Nat.dvd_sub_iff_right ht.le hn').mp hd
    exact hpr.not_dvd_one (by rw [←hc.gcd_eq_one]; exact Nat.dvd_gcd hd' hn')
  have h3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp he)
    have := hpr.two_le
    omega
  exact lt_of_not_ge fun hz => ((hmask p ((exact_mask p).mpr ⟨hpr,h3,hz⟩)).resolve_left hnd) hd
set_option maxHeartbeats 1200000 in
theorem prime_lower (he : Even N) (hn : 216 ≤ N) (hL : 21 ≤ log N) :
    tower N 1 1 Z₀ (maskList 2) - √N ≤ hS N Z₀ 1 := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl (raw_prime_unit hL))
  unfold tower hS
  rw [show rows .first N Z₀ = (range N).filter (· ∈ rows .first N Z₀) from
      (filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))).symm,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro n hn'
  have ht := mem_range.mp hn'
  have hw := seen (N:=N) (I:=maskList 2) (m:=1) (q:=1) (z:=Z₀) ht
  by_cases hr : n ∈ rows .first N Z₀
  · have hh := mem_rows.mp hr
    rw [ite_eq_left hr,ite_eq_left (one_dvd _),ite_eq_left (And.intro hh.2.1 hh.2.2.1)]
    linarith only [hw.2]
  rw [ite_eq_right hr,zero_add]
  split
  · rename_i hp
    have h0 := not_not.mp (mt (keep_prime he hn ht hp.1 hp.2) hr)
    rw [h0,raw,ArithmeticFunction.vonMangoldt_apply_prime hp.1,ChenLoghat.weight,sub_self]
  · simpa using hw.2
end ChenLoghat
end
end

/- LoghatWeighted -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
def rho (N : ℕ) := 6 / √N
set_option maxHeartbeats 1200000 in
theorem gross (hn : 0 < N) : B .first N Z₀ * rho N = √N * V N Z₀ := by
  have hn' : (0:ℝ) < N := by positivity
  rw [B,rho]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring
set_option maxHeartbeats 1200000 in
lemma masked_cost (N i : ℕ) : 0 ≤ v (maskList i) :=
  (prob_range (N:=N) (mask_ok i).1 (fun p hp => ((mask_ok i).2 p hp).2.1)).2.2.le
set_option maxHeartbeats 1200000 in
def intercept (m i : ℕ) := v (maskList i) / (5/16) / (m.totient:ℝ)
set_option maxHeartbeats 1200000 in
def slope (m i : ℕ) := v (maskList i) / (5/16) * (2:ℝ)^(maskList i).length *
  (0.4583*(log m + log (maskList i).prod/2) - 0.37)
set_option maxHeartbeats 1200000 in
lemma positive_log (hm : 11 ≤ m) :
    0 ≤ 0.4583*(log m + log (maskList i).prod/2) - 0.37 := by
  have h : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [exp_one_lt_d9,show (11:ℝ) ≤ m by exact_mod_cast hm]
  linarith only [h,log_natCast_nonneg (maskList i).prod]
set_option maxHeartbeats 1200000 in
lemma price_nonneg (N i : ℕ) (hm : 11 ≤ m) : 0 ≤ intercept m i + rho N * slope m i := by
  have h := masked_cost N i
  have hg := positive_log (i:=i) hm
  unfold intercept rho slope
  positivity
set_option maxHeartbeats 1200000 in
lemma normalized (hn : 0 < N) (hm : 11 ≤ m) (i : ℕ) :
    prob N (maskList i) * ((N:ℝ)/6/m.totient) +
      2^(maskList i).length * v (maskList i) *
        (√N*(0.4583*log m+ -0.37) + √N*0.4583*log (maskList i).prod/2) ≤
    B .first N Z₀ * (intercept m i + rho N * slope m i) := by
  have ht : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [mul_add (B .first N Z₀),←mul_assoc _ (rho N),gross hn]
  apply add_le_add
  · rw [B,intercept]
    field_simp
    linarith only [prob_sub N i]
  · have hs : 0 ≤ slope m i := by
      have hv := masked_cost N i
      unfold slope
      exact mul_nonneg (by positivity) (positive_log hm)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density N) (sqrt_nonneg _)) hs)
    exact le_of_eq (by unfold slope; ring)
set_option maxHeartbeats 1200000 in
theorem marked_estimate (hn : 4 ≤ N) (hL : 21 ≤ log N)
    (hp : q.Prime) (hq : 11 ≤ q) (ha : log q ≤ log N/3)
    (he : m=q ∨ m=q^2) (i : ℕ) :
    hS N Z₀ m ≤ B .first N Z₀ * (intercept m i + rho N * slope m i) := by
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  by_cases hu : N.Coprime m
  · have hi := mask_ok i
    have hcp : q.Coprime (maskList i).prod := by
      apply list_coprime
      intro p hh
      obtain ⟨hpr,_,hb⟩ := hi.2 p hh
      have hx : (11:ℝ) ≤ q := by exact_mod_cast hq
      exact hp.coprime_iff_not_dvd.mpr (fun h => (hb.trans_lt
        (cut_size.2.trans_le hx)).not_ge (Nat.cast_le.mpr (Nat.le_of_dvd hpr.pos h)))
    have hc : m.Coprime (maskList i).prod := by
      rcases he with e|e <;> rw [e]
      · exact hcp
      · exact hcp.pow_left 2
    have hd : q ∣ m := by rcases he with e|e <;> simp [e]
    have h₀ := unused_marked hL le_rfl hp hq ha he hu
    have h₁ := (abs_le.mp (tower_bound h₀ (by omega) hi.1 hi.2 hc)).2
    apply (prime_upper hd i).trans
    apply le_trans _ (normalized (by omega) hm i)
    linarith only [h₁]
  · rw [hS_inactive hu]
    exact mul_nonneg (B_pos hn _ _).le (price_nonneg _ _ hm)
end ChenLoghat
end
end
