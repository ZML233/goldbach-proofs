import Mathlib

-- The centered finite difference is evaluated by Fourier transformation and Plancherel.
-- A Gamma integral gives the one-coordinate factor. Translation followed by scaling
-- recovers the simplex measure, with the radial powers cancelling since kδ = 5.
-- Fourier lemmas EF by Ptolemy, remaining argument by the Ubuntu coordinator (Codex).

noncomputable section
namespace RDelta
open Finset MeasureTheory

def T {k : ℕ} (x : Fin k → ℝ) (t : ℝ) := ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1:ℝ)^J.card * (max (t + (∑ i, x i) - 2*(∑ i ∈ J, x i)) 0)^2

namespace EF
variable {k : ℕ} (x : Fin k → ℝ)
def shift (J : Finset (Fin k)) := (∑ i, x i) - 2 * ∑ i ∈ J, x i

def diff (s : Finset (Fin k)) (f : ℝ → ℝ) : ℝ :=
  ∑ J ∈ s.powerset, (-1:ℝ)^J.card * f (shift x J)

lemma reduce {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s) (f : ℝ → ℝ) :
    diff x (insert i s) f = diff x s (fun t => f t - f (t-2*x i)) := by
  unfold diff
  rw [sum_powerset_insert hi,← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have h : i ∉ J := fun hh => hi (mem_powerset.mp hJ hh)
  have e : shift x (insert i J) = shift x J - 2*x i := by
    unfold shift
    rw [sum_insert h]
    ring
  rw [card_insert_of_notMem h,pow_succ,e]
  ring

lemma kill0 (s : Finset (Fin k)) (hs : 1 ≤ s.card) (c : ℝ) :
    diff x s (fun _ => c) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi _ => rw [reduce x hi]; simp [diff]

lemma kill1 (s : Finset (Fin k)) (hs : 2 ≤ s.card) (a b : ℝ) :
    diff x s (fun t => a*t+b) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi _ =>
    rw [card_insert_of_notMem hi] at hs
    rw [reduce x hi,← kill0 x s (by omega) (2*a*x i)]
    congr 1
    funext t
    ring

lemma kill2 (s : Finset (Fin k)) (hs : 3 ≤ s.card) (a : ℝ) :
    diff x s (fun t => (a+t)^2) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi _ =>
    rw [card_insert_of_notMem hi] at hs
    rw [reduce x hi]
    refine Eq.trans ?_ (kill1 x s (by omega) (4*x i) (4*x i*(a-x i)))
    congr 1
    funext t
    ring

lemma shift_range (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) (J : Finset (Fin k)) :
    -1 ≤ shift x J ∧ shift x J ≤ 1 := by
  have h : (∑ i ∈ J, x i) ≤ ∑ i, x i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) fun i _ _ => (hx i).le
  have h' : 0 ≤ ∑ i ∈ J, x i := sum_nonneg fun i _ => (hx i).le
  unfold shift
  constructor <;> linarith

lemma T_eq (t : ℝ) : T x t = ∑ J : Finset (Fin k), (-1:ℝ)^J.card * max (t + shift x J) 0 ^ 2 := by
  simp only [T,powerset_univ,shift,← add_sub_assoc]

lemma T_cont : Continuous (T x) := by unfold T; fun_prop

lemma T_out (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1)
    {t : ℝ} (ht : t ≤ -1 ∨ 1 ≤ t) : T x t = 0 := by
  rw [T_eq]
  rcases ht with ht|ht
  · exact sum_eq_zero fun J _ => by
      rw [max_eq_right (by linarith [(shift_range x hx hs J).2] : t+shift x J ≤ 0)]
      norm_num
  have h := kill2 x univ (by simp; omega) t
  rw [diff,powerset_univ] at h
  refine (sum_congr rfl ?_).trans h
  intro J _
  rw [max_eq_left (by linarith [(shift_range x hx hs J).1] : 0 ≤ t+shift x J)]

lemma T_odd (hk : 6 ≤ k) (he : Even k) (t : ℝ) : T x (-t) = -T x t := by
  rw [T_eq,T_eq,eq_neg_iff_add_eq_zero]
  have hr (f : Finset (Fin k) → ℝ) : (∑ J, f J) = ∑ J : Finset (Fin k), f Jᶜ :=
    (Equiv.sum_comp (Equiv.ofBijective (fun J : Finset (Fin k) => Jᶜ)
      (Function.Involutive.bijective compl_compl)) f).symm
  have h := kill2 x univ (by simp; omega) t
  rw [diff,powerset_univ] at h
  rw [hr (fun J => (-1:ℝ)^J.card * max (-t + shift x J) 0 ^ 2),← sum_add_distrib]
  refine (sum_congr rfl ?_).trans h
  intro J _
  have hc : (-1:ℝ)^Jᶜ.card = (-1:ℝ)^J.card := by
    have e : Jᶜ.card + J.card = k := by
      have := card_le_univ J
      rw [card_compl,Nat.sub_add_cancel this,Fintype.card_fin]
    have h1 : (-1:ℝ)^(Jᶜ.card+J.card) = 1 := by rw [e]; exact he.neg_one_pow
    rw [pow_add] at h1
    have h2 : (-1:ℝ)^J.card * (-1:ℝ)^J.card = 1 := by rw [← mul_pow]; norm_num
    exact mul_right_cancel₀ (by simp) (h1.trans h2.symm)
  have hsh : -t + shift x Jᶜ = -(t + shift x J) := by
    unfold shift
    linarith [sum_compl_add_sum J x]
  rw [hc,hsh]
  rcases le_total 0 (t + shift x J) with hh|hh
  · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh)]; ring
  · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]; ring

end EF
end RDelta
end

noncomputable section
namespace RDelta.EF
open Finset MeasureTheory

def kernel (a : ℂ) (b t : ℝ) := Complex.exp (a*t) * ((max (t+b) 0 : ℝ):ℂ)^2
def prim (a : ℂ) (b t : ℝ) :=
  Complex.exp (a*t) * (a^2*((t:ℂ)+b)^2-2*a*((t:ℂ)+b)+2)

lemma prim_deriv (a : ℂ) (b t : ℝ) :
    HasDerivAt (prim a b) (a^3 * (Complex.exp (a*t)*((t:ℂ)+b)^2)) t := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hb := h.add_const (b:ℂ)
  have hh := (h.const_mul a).cexp.mul
    ((((hb.pow 2).const_mul (a^2)).sub (hb.const_mul (2*a))).add_const (2:ℂ))
  convert hh using 1
  · rfl
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat]
  ring

lemma kernel_int (a : ℂ) (b u v : ℝ) : IntervalIntegrable (kernel a b) volume u v := by
  apply Continuous.intervalIntegrable
  unfold kernel
  fun_prop

lemma primitive (a : ℂ) {b : ℝ} (hb : -1 ≤ b ∧ b ≤ 1) :
    a^3 * (∫ t in (-1:ℝ)..1, kernel a b t) =
      Complex.exp a * (a^2*(1+(b:ℂ))^2-2*a*(1+(b:ℂ))+2) -
        2 * Complex.exp (-a*b) := by
  have e : (∫ t in (-1:ℝ)..-b, kernel a b t) = 0 := by
    have h : Set.EqOn (kernel a b) (fun _ => (0:ℂ)) (Set.uIcc (-1) (-b)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : (-1:ℝ) ≤ -b)] at ht
      simp [kernel,max_eq_right (show t+b ≤ 0 by linarith [ht.2])]
    rw [intervalIntegral.integral_congr h]; simp
  have h : Set.EqOn (kernel a b) (fun t => Complex.exp (a*t)*((t:ℂ)+b)^2)
      (Set.uIcc (-b) 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -b ≤ 1)] at ht
    simp [kernel,max_eq_left (show 0 ≤ t+b by linarith [ht.1])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (kernel_int a b (-1) (-b))
    (kernel_int a b (-b) 1), e,zero_add,intervalIntegral.integral_congr h,
    ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=prim a b)
    (fun t _ => prim_deriv a b t) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [prim,mul_neg,neg_mul]
  ring

variable {k : ℕ} (x : Fin k → ℝ)
lemma vanish (hk : 6 ≤ k) (a : ℂ) :
    (∑ J : Finset (Fin k), (-1:ℂ)^J.card *
      (a^2*(1+(shift x J:ℂ))^2-2*a*(1+(shift x J:ℂ))+2)) = 0 := by
  have h0 := congrArg Complex.ofReal (kill0 x univ (by simp; omega) 1)
  have h1 := congrArg Complex.ofReal (kill1 x univ (by simp; omega) 1 1)
  have h2 := congrArg Complex.ofReal (kill2 x univ (by simp; omega) 1)
  simp only [diff,powerset_univ,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_add,
    one_mul,mul_one] at h0 h1 h2
  rw [← show a^2 * (0:ℂ) - 2*a*0 + 2*0 = 0 by ring]
  conv_rhs => lhs; lhs; rhs; rw [← h2]
  conv_rhs => lhs; rhs; rhs; rw [← h1]
  conv_rhs => rhs; rhs; rw [← h0]
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end RDelta.EF
end

noncomputable section
namespace RDelta.EF
open Finset MeasureTheory Real FourierTransform

variable {k : ℕ} (x : Fin k → ℝ)
def signal (t : ℝ) : ℂ := T x t
def freq (u : ℝ) := 2 * π * u
def phase (s : ℝ) := -(s:ℂ) * Complex.I

lemma exp_product (a : ℂ) :
    (∑ J : Finset (Fin k), (-1:ℂ)^J.card * Complex.exp (-a*shift x J)) =
      ∏ i, (-Complex.exp (a*x i) + Complex.exp (-a*x i)) := by
  rw [prod_add (fun i => -Complex.exp (a*x i)) (fun i => Complex.exp (-a*x i)),
    powerset_univ]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_neg,← Complex.exp_sum,← Complex.exp_sum,mul_assoc,← Complex.exp_add,
    ← mul_sum,← mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum]
  congr 2
  have he := sum_sdiff (f:=x) (subset_univ J)
  unfold shift
  rw [← he]
  push_cast
  ring

lemma full_integral (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) (u : ℝ) :
    𝓕 (signal x) u = ∑ J : Finset (Fin k), (-1:ℂ)^J.card *
      ∫ t in (-1:ℝ)..1, kernel (phase (freq u)) (shift x J) t := by
  let a := phase (freq u)
  have he (t : ℝ) : Complex.exp (↑(-2 * π * t * u) * Complex.I) • signal x t =
      Complex.exp (a*t) * signal x t := by
    rw [smul_eq_mul]
    congr 2
    unfold a phase freq
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  have hoff : ∀ t ∉ Set.Ioc (-1:ℝ) 1, Complex.exp (a*t) * signal x t = 0 := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    rw [signal,T_out x hk hx hs (by grind),Complex.ofReal_zero,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have hsum (t : ℝ) : Complex.exp (a*t) * signal x t =
      ∑ J : Finset (Fin k), (-1:ℂ)^J.card * kernel a (shift x J) t := by
    rw [signal,T_eq,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun J _ => ?_
    unfold kernel
    push_cast
    ring
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (fun J _ =>
    (kernel_int a (shift x J) (-1) 1).const_mul ((-1:ℂ)^J.card))]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

lemma scaled (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) (u : ℝ) :
    (phase (freq u))^3 * 𝓕 (signal x) u =
      -2 * ∏ i, (-Complex.exp (phase (freq u)*x i) + Complex.exp (-phase (freq u)*x i)) := by
  let a := phase (freq u)
  rw [full_integral x hk hx hs,← exp_product]
  calc
    _ = Complex.exp a * (∑ J : Finset (Fin k), (-1:ℂ)^J.card *
          (a^2*(1+(shift x J:ℂ))^2-2*a*(1+(shift x J:ℂ))+2)) +
          -2 * ∑ J : Finset (Fin k), (-1:ℂ)^J.card * Complex.exp (-a*shift x J) := by
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun J _ => ?_
        rw [mul_left_comm,primitive _ (shift_range x hx hs J)]
        unfold a
        ring
    _ = _ := by rw [vanish x hk,mul_zero,zero_add]

lemma sine_factor (s y : ℝ) :
    -Complex.exp (phase s*y) + Complex.exp (-phase s*y) =
      2 * (Real.sin (s*y):ℂ) * Complex.I := by
  rw [show phase s*y = (-(s*y:ℝ):ℂ)*Complex.I by unfold phase; push_cast; ring,
    show -phase s*y = ((s*y:ℝ):ℂ)*Complex.I by unfold phase; push_cast; ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  ring

lemma norm_scaled (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) (u : ℝ) :
    |freq u|^3 * ‖𝓕 (signal x) u‖ =
      2 * ∏ i, (2 * |Real.sin (freq u*x i)|) := by
  have h := congrArg norm (scaled x hk hx hs u)
  simp_rw [sine_factor] at h
  simpa only [norm_mul,norm_pow,norm_prod,norm_neg,phase,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] using h

end RDelta.EF
end

/- The sesquilinear calculation follows Mathlib's
   Analysis.Distribution.SchwartzSpace.Fourier (SchwartzMap.integral_sesq_fourier_eq
   and integral_norm_sq_fourier), with pointwise inversion on continuous L¹ data. -/
noncomputable section
namespace RDelta.EF
open MeasureTheory Real FourierTransform Set
open scoped ComplexInnerProductSpace

lemma parseval {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hg : Integrable (𝓕 f)) :
    (∫ u, ‖𝓕 f u‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  have e : (∫ u, ⟪𝓕 f u, 𝓕 f u⟫) = ∫ t, ⟪f t, 𝓕⁻ (𝓕 f) t⟫ := by
    simpa only [flip_innerₗ] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf hg
  have ei : 𝓕⁻ (𝓕 f) = f := funext fun _ => hf.fourierInv_fourier_eq hg hc.continuousAt
  rw [ei] at e
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm,inner_self_eq_norm_sq_to_K] using e

lemma twice (f : ℝ → ℝ) (h : ∀ t, f (-t) = f t) :
    (∫ t, f t) = 2 * ∫ t in Ioi 0, f t := by
  have he (t : ℝ) : f |t| = f t := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,h]
  simpa only [he] using (integral_comp_abs (f:=f))

variable {k : ℕ} (x : Fin k → ℝ)

lemma supported {F : Type} [Zero F] {f : ℝ → F}
    (h : ∀ t, t ≤ -1 ∨ 1 ≤ t → f t = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro t ht
  by_contra hn
  simp only [mem_Icc] at hn
  exact ht (h t (by grind))

lemma signal_cont : Continuous (signal x) := Complex.continuous_ofReal.comp (T_cont x)

lemma signal_int (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    Integrable (signal x) := by
  apply (signal_cont x).integrable_of_hasCompactSupport
  exact supported fun t h => by rw [signal,T_out x hk hx hs h,Complex.ofReal_zero]

lemma power_int (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    IntegrableOn (fun t => (T x t)^2) (Ioi (0:ℝ)) := by
  apply Integrable.integrableOn
  apply ((T_cont x).pow 2).integrable_of_hasCompactSupport
  exact supported fun t h => by simp [T_out x hk hx hs h]

lemma norm_neg (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) (u : ℝ) :
    ‖𝓕 (signal x) (-u)‖ = ‖𝓕 (signal x) u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : freq u ≠ 0 := by unfold freq; exact mul_ne_zero (by positivity) hu
  apply mul_left_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr hn))
  have he := norm_scaled x hk hx hs (-u)
  simp only [show freq (-u) = -freq u by simp [freq],abs_neg,neg_mul,Real.sin_neg] at he
  exact he.trans (norm_scaled x hk hx hs u).symm

lemma transform_int (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    Integrable (𝓕 (signal x)) := by
  have hc : Continuous (𝓕 (signal x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (signal_int x hk hx hs)
  let g (u : ℝ) := ‖𝓕 (signal x) u‖
  have ht : IntegrableOn g (Ioi 1) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul (2 * (2:ℝ)^k)
    apply Integrable.mono' hi hc.norm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))] with u hu
    have hu' : 0 < u := lt_trans zero_lt_one hu
    change ‖‖𝓕 (signal x) u‖‖ ≤ _
    rw [norm_norm,Real.rpow_neg hu'.le,Real.rpow_ofNat,← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < u^3),mul_comm]
    have hfu : u ≤ |freq u| := by
      refine le_trans ?_ (le_abs_self _)
      exact le_mul_of_one_le_left hu'.le (by linarith [Real.pi_gt_three] : 1 ≤ 2*π)
    calc
      _ ≤ |freq u|^3 * ‖𝓕 (signal x) u‖ := by gcongr
      _ = _ := norm_scaled x hk hx hs u
      _ ≤ 2 * ∏ _i : Fin k, (2:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _))
      _ = _ := by simp
  have hpos : IntegrableOn g (Ici 0) := by
    have hmid : IntegrableOn g (Icc 0 1) := hc.norm.integrableOn_Icc
    apply (hmid.union ht).mono_set
    intro t ht'
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici] at *
    grind
  have hneg : IntegrableOn g (Iic 0) := by
    have ha : IntegrableOn g (Ici (-0)) := by simpa using hpos
    simpa only [g,norm_neg x hk hx hs] using ha.comp_neg_Iic
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  exact integrableOn_univ.mp ((hneg.union hpos).mono_set fun t _ => le_total t 0)

end RDelta.EF
end

noncomputable section
namespace RDelta
open Finset MeasureTheory
namespace EF
open Real FourierTransform

variable {k : ℕ} (x : Fin k → ℝ)

def density (s : ℝ) := (∏ i, (4 * Real.sin (s * x i)^2)) / s^6

lemma norm_formula (hk : 6 ≤ k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1)
    {u : ℝ} (hu : 0 < u) :
    ‖𝓕 (signal x) u‖^2 = 4 * density x (freq u) := by
  have hp : 0 < freq u := by unfold freq; positivity
  have h := congrArg (fun z : ℝ => z^2) (norm_scaled x hk hx hs u)
  rw [abs_of_pos hp,mul_pow,← pow_mul,mul_pow,← prod_pow] at h
  simp only [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at h
  rw [density,← mul_div_assoc,eq_div_iff (by positivity),mul_comm]
  exact h

lemma half_energy (hk : 6 ≤ k) (he : Even k) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    (∫ t in Set.Ioi (0:ℝ), (T x t)^2) =
      ∫ u in Set.Ioi (0:ℝ), ‖𝓕 (signal x) u‖^2 := by
  have h := parseval (signal_cont x) (signal_int x hk hx hs) (transform_int x hk hx hs)
  have hT (t : ℝ) : ‖signal x t‖^2 = (T x t)^2 := by
    rw [signal,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [hT] at h
  rw [twice (fun t => (T x t)^2) (by intro t; rw [T_odd x hk he,neg_sq]),
    twice (fun u => ‖𝓕 (signal x) u‖^2) (by intro u; rw [norm_neg x hk hx hs])] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h.symm

end EF

open EF

theorem energyFT {k : ℕ} (hk : 6 ≤ k) (he : Even k) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    IntegrableOn (fun t => (T x t)^2) (Set.Ioi (0:ℝ)) ∧
    (∫ t in Set.Ioi (0:ℝ), (T x t)^2) = 2 / Real.pi * ∫ s in Set.Ioi (0:ℝ), (∏ i, (4 * Real.sin (s * x i)^2)) / s^6 := by
  refine ⟨power_int x hk hx hs,?_⟩
  rw [half_energy x hk he hx hs]
  calc
    _ = ∫ u in Set.Ioi (0:ℝ), 4 * density x (2 * Real.pi * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hu => norm_formula x hk hx hs hu
    _ = 2 / Real.pi * ∫ s in Set.Ioi (0:ℝ), density x s := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (density x) 0
        (by positivity : (0:ℝ) < 2*Real.pi),mul_zero,smul_eq_mul,← mul_assoc]
      congr 1
      ring

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

lemma ofIntNe {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : (∫ a, f a ∂μ) ≠ 0) : Integrable f μ := by
  by_contra hh
  exact h (integral_undef hh)

lemma swapPositive {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f : α → β → ℝ) (hm : Measurable (Function.uncurry f))
    (hp : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, 0 ≤ f a b)
    (hi : ∀ᵐ a ∂μ, Integrable (f a) ν)
    (hne : (∫ a, ∫ b, f a b ∂ν ∂μ) ≠ 0) :
    (∫ b, ∫ a, f a b ∂μ ∂ν) = ∫ a, ∫ b, f a b ∂ν ∂μ := by
  refine (integral_integral_swap (f := f) ?_).symm
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi, (ofIntNe hne).congr ?_⟩
  filter_upwards [hp] with a ha
  exact integral_congr_ae <| ha.mono fun b h => (Real.norm_of_nonneg h).symm

lemma laplaceGamma {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ y : ℝ in Ioi 0, y ^ (a-1) * exp (-(t*y))) = t ^ (-a) * Gamma a := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha ht, one_div, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le]

lemma betaReal {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (∫ y : ℝ in Ioi 0, y ^ (a-1) / (1+y)) = π / sin (π*a) := by
  let f (t y : ℝ) := y ^ (a-1) * exp (-((1+y)*t))
  have inner (t : ℝ) (ht : 0 < t) :
      (∫ y in Ioi 0, f t y) = exp (-t) * t ^ (-a) * Gamma a := by
    rw [mul_assoc, ← laplaceGamma ha ht, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    unfold f
    rw [show -((1+y)*t) = -t + -(t*y) by ring, exp_add]
    ring
  have big : (∫ t in Ioi 0, ∫ y in Ioi 0, f t y) = Gamma (1-a) * Gamma a := by
    rw [Gamma_eq_integral (sub_pos.mpr hb), ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [inner t ht, show (1-a)-1 = -a by ring]
  rw [← Gamma_mul_Gamma_one_sub, mul_comm, ← big]
  have sw := swapPositive (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0)) f
  rw [← sw]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have h : 0 < 1+y := add_pos one_pos hy
    simp only [f, ← neg_mul, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr h),
      mul_zero, exp_zero, div_eq_mul_inv, inv_neg, neg_mul_neg, one_mul]
  · unfold Function.uncurry f
    fun_prop
  · filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (rpow_nonneg (le_of_lt hy) _) (exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply ofIntNe
    rw [inner t ht]
    change 0 < t at ht
    positivity
  · rw [big]
    exact (mul_pos (Gamma_pos_of_pos (sub_pos.mpr hb)) (Gamma_pos_of_pos ha)).ne'

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

lemma scaledIntegral {δ : ℝ} (hδ : 0 < δ) (hl : δ < 2) :
    (∫ t : ℝ in Ioi 0, t^δ * (8 / (t * (t^2+4)))) =
      (2:ℝ)^δ * (π / sin (π*δ/2)) := by
  let g (t : ℝ) := t ^ δ * (8 / (t * (t^2+4)))
  let b (y : ℝ) := y ^ (δ/2-1) / (1+y)
  have e : (∫ y in Ioi 0, b y) = π / sin (π*δ/2) := by
    simpa only [b, ← mul_div_assoc] using betaReal (a := δ/2) (by linarith) (by linarith)
  have tr := integral_comp_mul_left_Ioi' g 0 (b := 2) two_pos
  rw [mul_zero, smul_eq_mul] at tr
  change (∫ t in Ioi 0, g t) = _
  rw [← tr, ← e, ← integral_comp_rpow_Ioi b (p := 2) two_ne_zero,
    ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change 0 < y at hy
  dsimp only [g, b]
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le,
      ← rpow_mul hy.le, show 2 * (δ / 2 - 1) = δ - 2 by ring,
      show (2:ℝ)-1 = 1 by norm_num, rpow_one, rpow_sub hy, rpow_two, abs_of_pos two_pos, smul_eq_mul]
  have hn : 0 < 1+y^2 := by positivity
  have hn' : 0 < (2*y)^2 + 4 := by positivity
  field_simp
  ring

lemma dampedCos {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => exp (-t*y) * cos (2*y)) (Ioi 0) ∧
    (∫ y in Ioi 0, exp (-t*y) * cos (2*y)) = t / (t^2+4) := by
  let z : ℂ := -t + 2*Complex.I
  have hz : z.re < 0 := by simp [z, ht]
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have h (y : ℝ) : exp (-t*y) * cos (2*y) = RCLike.re (Complex.exp (z * y)) := by
    simp [Complex.exp_re, z]
  simp_rw [h]
  constructor
  · exact hi.re
  · rw [integral_re hi, integral_exp_mul_complex_Ioi hz]
    simp [z, Complex.div_re, Complex.normSq_apply]
    ring

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

lemma dampedSin {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi 0, exp (-t*x) * (4 * sin x ^ 2)) = 8 / (t * (t^2+4)) := by
  have e (x : ℝ) : exp (-t*x) * (4 * sin x ^ 2) =
      2 * (exp (-t*x) - exp (-t*x) * cos (2*x)) := by
    rw [cos_two_mul_eq_one_sub]
    ring
  have ht' := neg_lt_zero.mpr ht
  simp_rw [e]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_Ioi ht' _) (dampedCos ht).1,
    integral_exp_mul_Ioi ht', (dampedCos ht).2, mul_zero, exp_zero]
  field_simp
  ring

def density (δ x : ℝ) : ℝ :=
  if 0 < x then x ^ (-δ) / x * (4 * sin x ^ 2) else 0

def normal (δ : ℝ) : ℝ := π * (2:ℝ)^δ / (Gamma (1+δ) * sin (π*δ/2))

lemma sinPos {δ : ℝ} (hδ : 0 < δ) (hl : δ < 2) : 0 < sin (π * δ / 2) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [Real.pi_pos]

lemma normalPos {δ : ℝ} (hδ : 0 < δ) (hl : δ < 2) : 0 < normal δ := by
  have := sinPos hδ hl
  unfold normal
  positivity

lemma sineIntegral {δ : ℝ} (hδ : 0 < δ) (hl : δ < 2) :
    (∫ x, density δ x) = normal δ := by
  let f (t x : ℝ) := t^δ * (exp (-t*x) * (4 * sin x ^ 2))
  have first (t : ℝ) (ht : 0 < t) :
      (∫ x in Ioi 0, f t x) = t^δ * (8 / (t * (t^2+4))) := by
    rw [← dampedSin ht, ← integral_const_mul]
  have second (x : ℝ) (hx : 0 < x) :
      (∫ t in Ioi 0, f t x) = Gamma (1+δ) * density δ x := by
    have aux : (∫ t in Ioi 0, t^δ * exp (-t*x)) = x ^ (-δ) / x * Gamma (1+δ) := by
      have e := laplaceGamma (a := 1+δ) (by positivity) hx
      rw [show 1+δ-1 = δ by ring, show -(1+δ) = -δ-1 by ring, rpow_sub hx, rpow_one] at e
      refine Eq.trans ?_ e
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [neg_mul, mul_comm t]
    unfold f density
    simp_rw [← mul_assoc]
    rw [integral_mul_const, integral_mul_const, aux, ite_eq_left hx]
    ring
  have big : (∫ t in Ioi 0, ∫ x in Ioi 0, f t x) =
      (2:ℝ)^δ * (π / sin (π*δ/2)) := by
    refine Eq.trans ?_ (scaledIntegral hδ hl)
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => first t ht
  have p := sinPos hδ hl
  have sw := swapPositive (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0)) f
  have sw' : (∫ x in Ioi 0, ∫ t in Ioi 0, f t x) =
      (2:ℝ)^δ * (π / sin (π*δ/2)) := by
    refine Eq.trans (sw ?_ ?_ ?_ ?_) big
    · unfold Function.uncurry f
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      filter_upwards with x
      change 0 < t at ht
      unfold f
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply ofIntNe
      rw [first t ht]
      change 0 < t at ht
      positivity
    · rw [big]
      positivity
  have ga : 0 < Gamma (1+δ) := Gamma_pos_of_pos (by positivity)
  apply mul_left_cancel₀ ga.ne'
  calc
    _ = ∫ x in Ioi 0, Gamma (1+δ) * density δ x := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx
        simp [density, show ¬0 < x from hx]
    _ = ∫ x in Ioi 0, ∫ t in Ioi 0, f t x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => (second x hx).symm
    _ = _ := by
        rw [sw']
        unfold normal
        field_simp

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

variable {l : ℕ} {δ : ℝ}

lemma densityNonneg (δ x : ℝ) : 0 ≤ density δ x := by
  unfold density
  split
  · positivity
  exact le_rfl

lemma densityMeas (δ : ℝ) : Measurable (density δ) := by
  unfold density
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

def slice (δ : ℝ) (y : Fin l → ℝ) (s : ℝ) :=
  (∏ i, density δ (y i)) * density δ (s - ∑ i, y i)

lemma sliceNonneg (δ : ℝ) (y : Fin l → ℝ) (s : ℝ) : 0 ≤ slice δ y s :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => densityNonneg _ _) (densityNonneg _ _)

lemma sliceMeas (l : ℕ) (δ : ℝ) :
    Measurable (Function.uncurry (slice (l := l) δ)) := by
  have := densityMeas δ
  unfold Function.uncurry slice
  fun_prop

lemma sliceZero (δ : ℝ) (y : Fin l → ℝ) {s : ℝ} (hs : s ≤ 0) :
    slice δ y s = 0 := by
  unfold slice
  by_cases ha : ∀ i, 0 < y i
  · have ht : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (ha i).le
    have : ¬0 < s - ∑ i, y i := by linarith
    simp [density, this]
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have hz : density δ (y i) = 0 := by simp [density, not_lt.mpr hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]

lemma translation (l : ℕ) (hδ : 0 < δ) (hl : δ < 2) :
    (∀ᵐ s : ℝ, Integrable fun y : Fin l → ℝ => slice δ y s) ∧
    (∫ s in Ioi 0, ∫ y : Fin l → ℝ, slice δ y s) = normal δ ^ (l+1) := by
  have e : (∫ y : Fin l → ℝ, ∫ s, slice δ y s) = normal δ ^ (l+1) := by
    simp_rw [slice, integral_const_mul, integral_sub_right_eq_self]
    rw [integral_mul_const, integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
      sineIntegral hδ hl, pow_succ]
  have n : normal δ ≠ 0 := (normalPos hδ hl).ne'
  have hi : Integrable (Function.uncurry (slice (l := l) δ)) := by
    apply (integrable_prod_iff (sliceMeas l δ).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with y
      have hi' : Integrable (density δ) := ofIntNe ((sineIntegral hδ hl).trans_ne n)
      exact (hi'.comp_sub_right (∑ i, y i)).const_mul (∏ i, density δ (y i))
    · refine (ofIntNe (e.trans_ne (pow_ne_zero _ n))).congr ?_
      filter_upwards with y
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      exact (Real.norm_of_nonneg (sliceNonneg δ y s)).symm
  refine ⟨(integrable_prod_iff' hi.aestronglyMeasurable |>.mp hi).1, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_integral_swap (f := slice (l := l) δ) hi, e]
  intro s hs
  have hh : s ≤ 0 := le_of_not_gt hs
  simp [sliceZero δ _ hh]

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

variable {l : ℕ} {δ : ℝ}

def radial (δ : ℝ) (s : ℝ) (y : Fin l → ℝ) : ℝ :=
  s^l * slice δ (s • y) s

lemma radialTotal (l : ℕ) (hδ : 0 < δ) (hl : δ < 2) :
    (∫ y : Fin l → ℝ, ∫ s in Ioi 0, radial δ s y) = normal δ ^ (l+1) := by
  obtain ⟨hy, h⟩ := translation l hδ hl
  have sc (s : ℝ) (hs : 0 < s) :
      (∫ y : Fin l → ℝ, radial δ s y) = ∫ y : Fin l → ℝ, slice δ y s := by
    have e := Measure.integral_comp_smul_of_nonneg volume
      (fun y : Fin l → ℝ => slice δ y s) s (hR := hs.le)
    rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at e
    unfold radial
    rw [integral_const_mul, e, mul_inv_cancel_left₀ (pow_ne_zero l hs.ne')]
  have tot : (∫ s in Ioi 0, ∫ y : Fin l → ℝ, radial δ s y) = normal δ ^ (l+1) :=
    Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun s hs => sc s hs) h
  refine Eq.trans (swapPositive (μ := volume.restrict (Ioi 0)) (ν := volume)
    (radial (l := l) δ) ?_ ?_ ?_ ?_) tot
  · have := densityMeas δ
    unfold Function.uncurry radial slice
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards with y
    exact mul_nonneg (pow_nonneg (le_of_lt hs) _) (sliceNonneg _ _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hy] with s hs hi
    exact (hi.comp_smul (show s ≠ 0 from ne_of_gt hs)).const_mul (s^l)
  exact tot.trans_ne (pow_ne_zero _ (normalPos hδ hl).ne')

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

variable {l : ℕ} {δ : ℝ}

def vec (y : Fin l → ℝ) (i : Fin (l+1)) :=
  if h : i.val < l then y ⟨i.val,h⟩ else 1 - ∑ j, y j

@[simp] lemma vec_cast (y : Fin l → ℝ) (i : Fin l) : vec y i.castSucc = y i := by
  simp [vec, i.isLt]

@[simp] lemma vec_last (y : Fin l → ℝ) : vec y (Fin.last l) = 1 - ∑ j, y j := by
  simp [vec]

lemma vec_sum (y : Fin l → ℝ) : ∑ i, vec y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

lemma slice_eq (δ s : ℝ) (y : Fin l → ℝ) :
    slice δ (s • y) s = ∏ i, density δ (s * vec y i) := by
  rw [Fin.prod_univ_castSucc]
  simp [slice, Pi.smul_apply, ← Finset.mul_sum, mul_sub]

lemma cancelScale {s : ℝ} (hs : 0 < s) (h : δ * (l+1 : ℕ) = 5) :
    s ^ l * ((s ^ (-δ) / s)^(l+1)) = 1 / s^6 := by
  have he : (s ^ (-δ)) ^ (l+1) = (s^5)⁻¹ := by
    rw [← rpow_mul_natCast hs.le, neg_mul, h, rpow_neg hs.le]
    norm_num
  rw [div_pow, he, pow_succ]
  field_simp
  ring

lemma prod_eq {s : ℝ} (hs : 0 < s) (x : Fin (l+1) → ℝ) (hx : ∀ i, 0 < x i)
    (h : δ * (l+1 : ℕ) = 5) :
    s ^ l * (∏ i, density δ (s * x i)) =
      ((∏ i, (x i)^(-δ)) / ∏ i, x i) * ((∏ i, (4 * sin (s * x i)^2)) / s^6) := by
  have eh (i : Fin (l+1)) : density δ (s * x i) =
      (s ^ (-δ) / s) * ((x i) ^ (-δ) / x i) * (4 * sin (s * x i)^2) := by
    rw [density, ite_eq_left (mul_pos hs (hx i)), mul_rpow hs.le (hx i).le, div_mul_div_comm]
  simp_rw [eh]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_div_distrib, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_assoc,
    cancelScale hs h]
  ring

end RDelta
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RDelta

variable {l : ℕ} {δ : ℝ}

def energy (δ : ℝ) (y : Fin l → ℝ) :=
  let x := vec y
  if ∀ i, 0 < x i then
    ((∏ i, x i ^ (-δ)) * ∫ t in Ioi (0:ℝ), (T x t)^2) /
      (((l+1).factorial:ℝ) * ∏ i, x i)
  else 0

lemma energyRadial (hk : 6 ≤ l+1) (he : Even (l+1)) (h : δ * (l+1 : ℕ) = 5)
    (y : Fin l → ℝ) :
    energy δ y = (2 / (π * (l+1).factorial)) * ∫ s in Ioi 0, radial δ s y := by
  dsimp only [energy]
  by_cases hx : ∀ i, 0 < vec y i
  · have e (s : ℝ) (hs : 0 < s) :
        radial δ s y = ((∏ i, (vec y i)^(-δ)) / ∏ i, vec y i) *
          ((∏ i, (4 * sin (s * vec y i)^2)) / s^6) := by
      rw [radial, slice_eq]
      exact prod_eq hs _ hx h
    have ee : (∫ s in Ioi 0, radial δ s y) =
        ∫ s in Ioi 0, ((∏ i, (vec y i)^(-δ)) / ∏ i, vec y i) *
          ((∏ i, (4 * sin (s * vec y i)^2)) / s^6) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs => e s hs
    rw [ite_eq_left hx, (energyFT hk he _ hx (vec_sum y)).2,
      ee, integral_const_mul]
    ring
  · rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    suffices (∫ s in Ioi 0, radial δ s y) = 0 by rw [this, mul_zero]
    refine Eq.trans (setIntegral_congr_fun (g := fun _ : ℝ => (0:ℝ)) measurableSet_Ioi ?_)
      (integral_zero _ _)
    intro s hs
    have hz : density δ (s * vec y i) = 0 :=
      ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) hi))
    dsimp only
    rw [radial, slice_eq, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

theorem total (l : ℕ) (hk : 6 ≤ l+1) (he : Even (l+1)) :
    let a : ℝ := 5 / ((l+1 : ℕ) : ℝ)
    Integrable (energy (l := l) a) ∧
      (∫ y : Fin l → ℝ, energy a y) = 2/(π*(l+1).factorial) * normal a ^ (l+1) := by
  intro a
  have pa : 0 < a := by unfold a; positivity
  have sz : a * (l+1 : ℕ) = 5 := div_mul_cancel₀ _ (by positivity)
  have hl : a < 2 := by
    have hh : (6:ℝ) ≤ ((l+1 : ℕ) : ℝ) := by exact_mod_cast hk
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have e : (∫ y : Fin l → ℝ, energy a y) =
      2/(π*(l+1).factorial) * normal a ^ (l+1) := by
    simp_rw [energyRadial hk he sz]
    rw [integral_const_mul, radialTotal l pa hl]
  refine ⟨ofIntNe (e.trans_ne ?_), e⟩
  have := normalPos pa hl
  positivity

end RDelta
end

theorem Conjectures.Goldbach.RoughWeightedDifferenceEnergy : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let T := fun (k : ℕ) (x : Fin k → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1:ℝ)^J.card * (max (t + (∑ i, x i) - 2*(∑ i ∈ J, x i)) 0)^2
    let E := fun (l : ℕ) (δ : ℝ) => mass l 1 (fun x =>
      (∏ i, (x i)^(-δ)) * ∫ t in Set.Ioi (0:ℝ), (T (l+1) x t)^2)
    ∀ l : ℕ, 6 ≤ l+1 → Even (l+1) →
      let k := l+1
      let δ : ℝ := 5/(k:ℝ)
      (∀ x : Fin k → ℝ, (∀ i, 0 < x i) → (∑ i, x i) = 1 →
        MeasureTheory.IntegrableOn (fun t => (T k x t)^2) (Set.Ioi (0:ℝ))) ∧
      MeasureTheory.Integrable (E l δ) ∧
      (∫ y, E l δ y) = 2/(Real.pi*k.factorial) *
        (Real.pi*(2:ℝ)^δ/(Real.Gamma (1+δ)*Real.sin (Real.pi*δ/2)))^k) := by
  classical
  intro lift mass T E l hk he k δ
  exact ⟨fun x hx hs => (RDelta.energyFT hk he x hx hs).1, RDelta.total l hk he⟩
