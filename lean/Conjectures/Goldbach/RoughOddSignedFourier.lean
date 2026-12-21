import Mathlib

-- Inversion for centered differences, a signed radial change of variables, and
-- the layer integral for arctan give the result. The exponential weight makes
-- the change in integration order absolutely convergent.
-- Fourier and kernel estimates by Ptolemy (gpt-6.3-astra), arctan moment by
-- Ramanujan (gpt-6.2-sol), radial argument and synthesis by Codex (gpt-6.3-astra).

/- Adapted from the RDelta finite-difference Fourier calculation by Ptolemy
   (EFBase, EFPrim, EFTransform and the integrability part of EFParseval).
   Only the transform and its absolute integrability are needed here. -/
noncomputable section
namespace RFour.FF

section
open Finset MeasureTheory
def T {k : ℕ} (x : Fin k → ℝ) (t : ℝ) := ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1:ℝ)^J.card * (max (t + (∑ i, x i) - 2*(∑ i ∈ J, x i)) 0)^2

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

end

section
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

end

section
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

end

section
open MeasureTheory Real FourierTransform Set
open scoped ComplexInnerProductSpace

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

end

end RFour.FF
end

noncomputable section
namespace RFour.FF
open Finset MeasureTheory Real FourierTransform

variable {k : ℕ} (x : Fin (k+1) → ℝ)

def signed (s : ℝ) := (∏ i, 2 * sin (s * x i)) / s^3

lemma signed_even (he : Even k) (s : ℝ) : signed x (-s) = signed x s := by
  unfold signed
  simp only [neg_mul,Real.sin_neg,mul_neg,prod_neg,card_univ,Fintype.card_fin,
    pow_succ (-1:ℝ) k,he.neg_one_pow]
  ring

lemma ipower (hk : 6 ≤ k) (he : Even k) :
    Complex.I^(k+1) = (-1:ℂ)^((k-2)/2) * Complex.I^3 := by
  have e : k+1 = 2*((k-2)/2)+3 := by obtain ⟨r,hr⟩ := he; omega
  rw [e,pow_add,pow_mul,Complex.I_sq]

lemma signed_transform (hk : 6 ≤ k) (he : Even k) (hx : ∀ i, 0 < x i)
    (hs : (∑ i, x i) = 1) {u : ℝ} (hu : u ≠ 0) :
    𝓕 (signal x) u = ((2 * (-1:ℝ)^((k-2)/2) * signed x (freq u) : ℝ) : ℂ) := by
  have hn : freq u ≠ 0 := mul_ne_zero (by positivity : 2*π ≠ 0) hu
  have hn' : (freq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hp : phase (freq u) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hn') Complex.I_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 3 hp)
  rw [scaled x (by omega) hx hs]
  simp_rw [sine_factor]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ipower hk he]
  unfold signed phase
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_div,Complex.ofReal_prod]
  field_simp

lemma recover (hk : 6 ≤ k) (he : Even k) (hx : ∀ i, 0 < x i)
    (hs : (∑ i, x i) = 1) :
    T x 0 = 2 * (-1:ℝ)^((k-2)/2) * ∫ u : ℝ, signed x (freq u) := by
  have hk' : 6 ≤ k+1 := by omega
  have hi := (signal_int x hk' hx hs).fourierInv_fourier_eq
    (transform_int x hk' hx hs) ((signal_cont x).continuousAt (x := 0))
  rw [Real.fourierInv_eq'] at hi
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at hi
  apply Complex.ofReal_injective
  change signal x 0 = _
  rw [← hi,← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  have hn : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with u hu
  exact signed_transform x hk he hx hs hu

end RFour.FF
end

noncomputable section
namespace RFour
open Finset MeasureTheory Real

theorem oddFT {k : ℕ} (hk : 6 ≤ k) (he : Even k) (x : Fin (k+1) → ℝ) (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) = 1) :
    (∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset, (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2) =
      2 * (-1:ℝ)^((k-2)/2) / π * ∫ s in Set.Ioi (0:ℝ), (∏ i, (2 * sin (s * x i))) / s^3 := by
  have ht (u : ℝ) : FF.signed x (FF.freq (-u)) = FF.signed x (FF.freq u) := by
    rw [show FF.freq (-u) = -FF.freq u by simp [FF.freq],FF.signed_even x he]
  calc
    _ = FF.T x 0 := by rw [FF.T,hs,zero_add]
    _ = 2 * (-1:ℝ)^((k-2)/2) * ∫ u : ℝ, FF.signed x (FF.freq u) :=
      FF.recover x hk he hx hs
    _ = 2 * (-1:ℝ)^((k-2)/2) / π * ∫ s in Set.Ioi (0:ℝ), FF.signed x s := by
      rw [FF.twice (fun u => FF.signed x (FF.freq u)) ht]
      unfold FF.freq
      rw [integral_comp_mul_left_Ioi (FF.signed x) 0 (by positivity : 0 < 2*π),
        mul_zero,smul_eq_mul]
      ring

end RFour
end

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology Interval
namespace RFour

lemma foCosLaplace {t : ℝ} (ht : 0<t) (r : ℝ) :
    (∫ x in Ioi 0, cos (r*x) * exp (-(t*x))) = t/(t^2+r^2) := by
  let a : ℂ := -(t:ℂ)+(r:ℂ)*Complex.I
  have ha : a.re < 0 := by simp [a]; linarith
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have he := integral_exp_mul_complex_Ioi ha 0
  have hre (x : ℝ) : (Complex.exp (a*(x:ℂ))).re = cos (r*x)*exp (-(t*x)) := by
    rw [Complex.exp_re]
    have h₁ : (a*(x:ℂ)).re = -(t*x) := by simp [a,Complex.mul_re]
    have h₂ : (a*(x:ℂ)).im = r*x := by simp [a,Complex.mul_im]
    rw [h₁,h₂,mul_comm]
  simp_rw [← hre]
  have hreal := integral_re hi
  change (∫ x : ℝ in Ioi 0, (Complex.exp (a*(x:ℂ))).re) = (∫ x : ℝ in Ioi 0, Complex.exp (a*(x:ℂ))).re at hreal
  rw [hreal,he]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  simp [a,Complex.div_re,Complex.normSq_apply]
  ring

lemma foCosAverage {x : ℝ} (hx : 0 < x) :
    (∫ r in Ioc (0:ℝ) 1, cos (r*x)) = sin x / x := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_comp_mul_right _ hx.ne',integral_cos]
  simp [div_eq_mul_inv,mul_comm]

lemma factor {t : ℝ} (ht : 0 < t) :
    (∫ x in Set.Ioi 0, (2 * sin x / x) * exp (-(t*x))) = 2 * arctan (1/t) := by
  have hE : IntegrableOn (fun x : ℝ => exp (-(t*x))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
    integrableOn_const (by simp)
  have hM : Integrable (fun p : ℝ×ℝ => exp (-(t*p.1))*cos (p.2*p.1))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    apply (hE.mul_prod h1).mono' (by fun_prop)
    filter_upwards [] with p
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.norm_eq_abs]
    simp only [mul_one]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hswap := integral_integral_swap (f := fun x r : ℝ => exp (-(t*x))*cos (r*x)) hM
  calc
    _ = 2 * ∫ x in Ioi 0, (∫ r in Ioc (0:ℝ) 1, exp (-(t*x))*cos (r*x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 2*sin x/x*exp (-(t*x)) = 2*(∫ r in Ioc (0:ℝ) 1, exp (-(t*x))*cos (r*x))
      rw [integral_const_mul,foCosAverage hx]
      ring
    _ = 2 * ∫ r in Ioc (0:ℝ) 1, (∫ x in Ioi 0, exp (-(t*x))*cos (r*x)) := by rw [hswap]
    _ = 2 * ∫ r in Ioc (0:ℝ) 1, t/(t^2+r^2) := by
      apply congrArg (fun y : ℝ => 2*y)
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change (∫ x : ℝ in Ioi 0, exp (-(t*x))*cos (r*x)) = t/(t^2+r^2)
      simp_rw [mul_comm (exp (-(t* _)))]
      exact foCosLaplace ht r
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul,integral_inv_sq_add_sq ht.ne']
      simp [ht.ne']

end RFour
end

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology
namespace RFour

def foCot (z : ℝ) : ℝ := cos (z/2) / sin (z/2)

lemma foSin_pos {z : ℝ} (hz : z ∈ Ioo 0 π) : 0 < sin (z/2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2,pi_pos])

lemma foCos_pos {z : ℝ} (hz : z ∈ Ioo 0 π) : 0 < cos (z/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hz.1,pi_pos],by linarith [hz.2]⟩

lemma foCot_pos {z : ℝ} (hz : z ∈ Ioo 0 π) : 0 < foCot z :=
  div_pos (foCos_pos hz) (foSin_pos hz)

lemma foHeight_pos {t : ℝ} (ht : 0 < t) : 0 < 2*arctan (1/t) := by
  have h := arctan_pos.mpr (show 0 < 1/t by positivity)
  positivity

lemma foHeight_lt (t : ℝ) : 2*arctan (1/t) < π := by linarith [arctan_lt_pi_div_two (1/t)]

lemma foCot_iff {z t : ℝ} (hz : z ∈ Ioo 0 π) (ht : 0<t) :
    t < foCot z ↔ z < 2*arctan (1/t) := by
  have h₁ : z/2 = arctan (tan (z/2)) :=
    (arctan_tan (by linarith [hz.1,pi_pos]) (by linarith [hz.2])).symm
  have hs := foSin_pos hz
  have hc := foCos_pos hz
  calc
    t < foCot z ↔ t < cos (z/2)/sin (z/2) := Iff.rfl
    _ ↔ t*sin (z/2) < cos (z/2) := lt_div_iff₀ hs
    _ ↔ sin (z/2)/cos (z/2) < 1/t := by
      rw [div_lt_div_iff₀ hc ht,one_mul,mul_comm t]
    _ ↔ arctan (tan (z/2)) < arctan (1/t) := by rw [tan_eq_sin_div_cos,arctan_lt_arctan_iff]
    _ ↔ _ := by rw [← h₁]; constructor <;> intro h <;> linarith

lemma foCot_bound {z : ℝ} (hz : z ∈ Ioo 0 π) : foCot z ≤ π/z := by
  have hs := foSin_pos hz
  have hsin : z/π ≤ sin (z/2) := by
    have h := mul_le_sin (x:=z/2) (by linarith [hz.1]) (by linarith [hz.2])
    convert h using 1
    ring
  calc
    _ ≤ 1/sin (z/2) := div_le_div_of_nonneg_right (cos_le_one _) hs.le
    _ ≤ 1/(z/π) := one_div_le_one_div_of_le (div_pos hz.1 pi_pos) hsin
    _ = _ := by rw [one_div_div]

lemma foCotIntegrable (k : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun z : ℝ => z^k*(foCot z)^2) (Icc 0 π) := by
  have hB : IntegrableOn (fun z : ℝ => π^2*z^(k-2)) (Icc 0 π) :=
    (by fun_prop : Continuous (fun z : ℝ => π^2*z^(k-2))).integrableOn_Icc
  rw [integrableOn_Icc_iff_integrableOn_Ioo] at hB ⊢
  apply hB.mono' (by unfold foCot; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hz0 : 0 < z := hz.1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ z^k*(π/z)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (foCot_pos hz).le (foCot_bound hz) 2) (by positivity)
    _ = _ := by
      have he : z^k = z^(k-2)*z^2 := by rw [← pow_add]; congr 1; omega
      rw [he]
      field_simp [hz.1.ne']

end RFour
end

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology Interval
namespace RFour

def foLayer (k : ℕ) (z t : ℝ) : ℝ :=
  if t < foCot z then z^k*t else 0

lemma foLayer_mask (k : ℕ) (z : ℝ) :
    foLayer k z = (Iio (foCot z)).indicator (fun t => z^k*t) := by
  funext t
  rfl

lemma foCut_Ioi {a : ℝ} (f : ℝ → ℝ) :
    (∫ t in Ioi 0, (Iio a).indicator f t) = ∫ t in Ioo 0 a, f t := by
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have he : Iio a ∩ Ioi (0:ℝ) = Ioo 0 a := by ext t; simp [and_comm]
  rw [he]

lemma foLayer_integrable_t (k : ℕ) {z : ℝ} (_hz : z ∈ Ioo 0 π) :
    IntegrableOn (foLayer k z) (Ioi 0) := by
  rw [foLayer_mask,IntegrableOn,integrable_indicator_iff measurableSet_Iio,
    IntegrableOn,Measure.restrict_restrict measurableSet_Iio]
  have he : Iio (foCot z) ∩ Ioi (0:ℝ) = Ioo 0 (foCot z) := by ext t; simp [and_comm]
  rw [he]
  exact (by fun_prop : Continuous (fun t : ℝ => z^k*t)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma foLayer_integral_t (k : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 π) :
    (∫ t in Ioi 0, foLayer k z t) = z^k*(foCot z)^2/2 := by
  rw [foLayer_mask,foCut_Ioi,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (foCot_pos hz).le,intervalIntegral.integral_const_mul,
    integral_id]
  ring

lemma foLayer_norm_integral_t (k : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 π) :
    (∫ t in Ioi 0, ‖foLayer k z t‖) = z^k*(foCot z)^2/2 := by
  rw [← foLayer_integral_t k hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ‖foLayer k z t‖ = foLayer k z t
  rw [Real.norm_eq_abs, abs_of_nonneg]
  unfold foLayer
  have hz0 : 0 < z := hz.1
  have ht0 : 0 < t := ht
  split <;> positivity

lemma foLayer_prod_integrable (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun p : ℝ×ℝ => foLayer k p.1 p.2)
      ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun p : ℝ×ℝ => foLayer k p.1 p.2) := by
    unfold foLayer
    apply Measurable.ite (measurableSet_lt measurable_snd (by unfold foCot; fun_prop))
    · fun_prop
    · fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact foLayer_integrable_t k hz
  · have hi := foCotIntegrable k hk
    rw [integrableOn_Icc_iff_integrableOn_Ioo] at hi
    have hh := hi.div_const 2
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (foLayer_norm_integral_t k hz).symm

lemma foLayer_integral_z (k : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ z in Ioo 0 π, foLayer k z t) = t*(2*arctan (1/t))^(k+1)/((k:ℝ)+1) := by
  let a := 2*arctan (1/t)
  have ha0 : 0<a := foHeight_pos ht
  have haπ : a<π := foHeight_lt t
  have hmask : (∫ z in Ioo 0 π, foLayer k z t) =
      ∫ z in Ioo 0 π, (Iio a).indicator (fun z => z^k*t) z := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    simp only [foLayer,indicator,mem_Iio]
    have he : t < foCot z ↔ z < a := foCot_iff hz ht
    simp only [he]
  rw [hmask,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio a ∩ Ioo (0:ℝ) π = Ioo 0 a := by
    ext z
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    constructor
    · rintro ⟨h,hl,_⟩
      exact ⟨hl,h⟩
    · rintro ⟨hl,h⟩
      exact ⟨h,hl,h.trans haπ⟩
  rw [hset,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha0.le,
    intervalIntegral.integral_mul_const,integral_pow]
  change (a^(k+1)-0^(k+1))/((k:ℝ)+1)*t = t*a^(k+1)/((k:ℝ)+1)
  rw [zero_pow (by omega),sub_zero]
  ring

end RFour
end

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology
namespace RFour

lemma moment (k : ℕ) (hk : 6 ≤ k) :
    IntegrableOn (fun z : ℝ => z^k * (cos (z/2) / sin (z/2))^2) (Set.Icc 0 π) ∧
    (∫ t : ℝ in Set.Ioi 0, t * (2 * arctan (1/t))^(k+1)) =
      ((k:ℝ)+1)/2 * ∫ z in Set.Icc 0 π, z^k * (cos (z/2) / sin (z/2))^2 := by
  have hk' : 2 ≤ k := by omega
  refine ⟨foCotIntegrable k hk',?_⟩
  have hswap := integral_integral_swap (f := foLayer k) (foLayer_prod_integrable k hk')
  have hz : (∫ z in Ioo 0 π, ∫ t in Ioi 0, foLayer k z t) =
      (∫ z in Icc 0 π, z^k*(foCot z)^2)/2 := by
    rw [integral_Icc_eq_integral_Ioo,← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioo
    exact fun z hz => foLayer_integral_t k hz
  have ht : (∫ t in Ioi 0, ∫ z in Ioo 0 π, foLayer k z t) =
      (∫ t : ℝ in Ioi 0, t*(2*arctan (1/t))^(k+1))/((k:ℝ)+1) := by
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun t ht => foLayer_integral_z k ht
  rw [hz,ht] at hswap
  change (∫ t : ℝ in Ioi 0, t*(2*arctan (1/t))^(k+1)) =
    ((k:ℝ)+1)/2 * ∫ z in Icc 0 π, z^k*(foCot z)^2
  have he := congrArg (fun r : ℝ => r*((k:ℝ)+1)) hswap.symm
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)] at he
  exact he.trans (by ring)

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

def kern (t x : ℝ) :=
  if 0 < x then 2 * sin x / x * exp (-(t*x)) else 0

lemma kernMeas : Measurable (Function.uncurry kern) := by
  unfold Function.uncurry kern
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const

end RFour
end

noncomputable section
namespace RFour
open MeasureTheory Real Set Filter

private def major (a t : ℝ) : ℝ → ℝ :=
  (Ioi (0:ℝ)).indicator fun x => 2 * (x ^ (a-1) * exp (-(t*x)))

private lemma major_int {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Integrable (major a t) := by
  rw [major,integrable_indicator_iff measurableSet_Ioi]
  apply Integrable.const_mul
  simpa only [IntegrableOn,Real.rpow_one,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1) one_pos ht

private lemma kern_major {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (t x : ℝ) :
    ‖kern t x‖ ≤ major a t x := by
  by_cases hx : 0 < x
  · have h : |sin x| ≤ x^a := by
      rcases le_total x 1 with h|h
      · exact Real.abs_sin_le_abs.trans ((abs_of_pos hx).le.trans
          ((Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hx h ha')))
      exact (Real.abs_sin_le_one _).trans (Real.one_le_rpow h ha.le)
    rw [kern,ite_eq_left hx,major,indicator_of_mem (Set.mem_Ioi.mpr hx),Real.norm_eq_abs,
      abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hx,
      abs_of_pos (Real.exp_pos _),Real.rpow_sub hx,Real.rpow_one,← mul_assoc,← mul_div_assoc]
    gcongr
  simp [kern,major,hx]

lemma kernInt {t : ℝ} (ht : 0 < t) : Integrable (kern t) := by
  have hm : Measurable (kern t) := kernMeas.comp (measurable_const.prodMk measurable_id)
  exact (major_int one_pos ht).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (kern_major one_pos le_rfl t))

private lemma kern_L1 {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) :
    (∫ x : ℝ, ‖kern t x‖) ≤ (2 * Gamma a) * (1/t)^a := by
  refine (integral_mono (kernInt ht).norm (major_int ha ht) (kern_major ha ha' t)).trans_eq ?_
  rw [major,integral_indicator measurableSet_Ioi,integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht]
  ring

lemma normMoment {k : ℕ} (hk : 6 ≤ k) :
    IntegrableOn (fun t : ℝ => t * (∫ x : ℝ, ‖kern t x‖)^(k+1)) (Set.Ioi 0) := by
  let g (t : ℝ) := ∫ x : ℝ, ‖kern t x‖
  have hg : StronglyMeasurable g := kernMeas.norm.stronglyMeasurable.integral_prod_right'
  have hgn (t : ℝ) : 0 ≤ g t := integral_nonneg fun _ => norm_nonneg _
  have hm : Measurable (fun t => t * g t ^ (k+1)) := measurable_id.mul (hg.measurable.pow_const (k+1))
  let a := ((↑(k+1 : ℕ) : ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos k : 1 ≤ k+1))
  have hlo : IntegrableOn (fun t => t * g t ^ (k+1)) (Ioc (0:ℝ) 1) := by
    have hC : IntegrableOn (fun _ : ℝ => (2 * Gamma a)^(k+1)) (Ioc (0:ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    apply Integrable.mono' hC hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : 0 < t := ht.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht'.le (pow_nonneg (hgn t) _))]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgn t) (kern_L1 ha ha' ht') (k+1))
      ht'.le).trans_eq ?_
    rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) (by omega : k+1 ≠ 0)]
    field_simp
  have hhi : IntegrableOn (fun t => t * g t ^ (k+1)) (Ioi (1:ℝ)) := by
    have hpow := integrableOn_Ioi_rpow_of_lt (by exact_mod_cast
      (show -(k:ℤ) < -1 by omega) : -(k:ℝ) < -1) (by norm_num : (0:ℝ) < 1)
    apply Integrable.mono' (hpow.const_mul ((2:ℝ)^(k+1))) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht'.le (pow_nonneg (hgn t) _))]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgn t) (kern_L1 one_pos le_rfl ht') (k+1))
      ht'.le).trans_eq ?_
    rw [Gamma_one,mul_one,Real.rpow_one,Real.rpow_neg ht'.le,Real.rpow_natCast,
      mul_pow,div_pow,one_pow,pow_succ t]
    field_simp
  apply (hlo.union hhi).mono_set
  intro t ht
  exact (le_or_gt t 1).imp (fun h => ⟨ht,h⟩) id

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

variable {l : ℕ} {f : ℝ → ℝ}

def vec (y : Fin l → ℝ) (i : Fin (l+1)) :=
  if h : i.val < l then y ⟨i.val,h⟩ else 1 - ∑ j, y j

@[simp] lemma vec_cast (y : Fin l → ℝ) (i : Fin l) : vec y i.castSucc = y i := by
  simp [vec, i.isLt]

@[simp] lemma vec_last (y : Fin l → ℝ) : vec y (Fin.last l) = 1 - ∑ j, y j := by
  simp [vec]

lemma vec_sum (y : Fin l → ℝ) : ∑ i, vec y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

def slice (f : ℝ → ℝ) (y : Fin l → ℝ) (s : ℝ) :=
  (∏ i, f (y i)) * f (s - ∑ i, y i)

lemma slice_eq (f : ℝ → ℝ) (s : ℝ) (y : Fin l → ℝ) :
    slice f (s • y) s = ∏ i, f (s * vec y i) := by
  rw [Fin.prod_univ_castSucc]
  simp [slice, Pi.smul_apply, ← Finset.mul_sum, mul_sub]

lemma sliceZero (hz : ∀ x ≤ 0, f x = 0) (y : Fin l → ℝ) {s : ℝ} (hs : s ≤ 0) :
    slice f y s = 0 := by
  unfold slice
  by_cases ha : ∀ i, 0 < y i
  · have ht : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (ha i).le
    rw [hz _ (by linarith : s - ∑ i, y i ≤ 0), mul_zero]
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi), zero_mul]

lemma sliceInt (l : ℕ) (hm : Measurable f) (hi : Integrable f) :
    Integrable (Function.uncurry (slice (l := l) f)) := by
  have hm' : Measurable (Function.uncurry (slice (l := l) f)) := by
    unfold Function.uncurry slice
    fun_prop
  apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact (hi.comp_sub_right (∑ i, y i)).const_mul (∏ i, f (y i))
  · have hp : Integrable (fun y : Fin l → ℝ => ∏ i, f (y i)) :=
      Integrable.fintype_prod (f := fun _ : Fin l => f) (μ := fun _ => volume) fun _ => hi
    have ec (y : Fin l → ℝ) : (∫ s, ‖slice f y s‖) =
        ‖∏ i, f (y i)‖ * ∫ s, ‖f s‖ := by
      simp_rw [slice, norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun s => ‖f s‖)]
    change Integrable (fun y : Fin l → ℝ => ∫ s, ‖slice f y s‖)
    simp_rw [ec]
    exact hp.norm.mul_const _

lemma translated (l : ℕ) (hm : Measurable f) (hi : Integrable f) (hz : ∀ x ≤ 0, f x = 0) :
    (∫ s in Ioi 0, ∫ y : Fin l → ℝ, slice f y s) = (∫ r, f r) ^ (l+1) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_integral_swap (f := slice (l := l) f) (sliceInt l hm hi)]
  · simp_rw [slice, integral_const_mul, integral_sub_right_eq_self]
    rw [integral_mul_const, integral_fintype_prod_volume_eq_pow, Fintype.card_fin, pow_succ]
  intro s hs
  simp [sliceZero hz _ (le_of_not_gt hs)]

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

variable {l : ℕ} {f : ℝ → ℝ}

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

def radial (f : ℝ → ℝ) (s : ℝ) (y : Fin l → ℝ) :=
  s^l * slice f (s • y) s

lemma scaleSlice (l : ℕ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y : Fin l → ℝ, radial f s y) = ∫ y : Fin l → ℝ, slice f y s := by
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Fin l → ℝ => slice f y s) s (hR := hs.le)
  rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at e
  unfold radial
  rw [integral_const_mul, e, mul_inv_cancel_left₀ (pow_ne_zero l hs.ne')]

lemma radial_norm (f : ℝ → ℝ) (y : Fin l → ℝ) {s : ℝ} (hs : 0 < s) :
    ‖radial f s y‖ = radial (fun z => ‖f z‖) s y := by
  simp only [radial, slice, norm_mul, Real.norm_of_nonneg (pow_nonneg hs.le l), norm_prod]

lemma radialInt (l : ℕ) (hm : Measurable f) (hi : Integrable f) :
    Integrable (Function.uncurry (radial (l := l) f)) (ray.prod volume) := by
  have hm' : Measurable (Function.uncurry (radial (l := l) f)) := by
    unfold Function.uncurry radial slice
    fun_prop
  have hy := (integrable_prod_iff' (sliceInt l hm hi).aestronglyMeasurable).mp (sliceInt l hm hi)
  refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hy.1] with s hs hi'
    exact (hi'.comp_smul (show s ≠ 0 from ne_of_gt hs)).const_mul (s^l)
  · refine hy.2.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change (∫ y : Fin l → ℝ, ‖slice f y s‖) = ∫ y : Fin l → ℝ, ‖radial f s y‖
    simp_rw [radial_norm f _ hs]
    rw [scaleSlice l _ hs]
    simp only [slice, norm_mul, norm_prod]

lemma radialEq (l : ℕ) (hm : Measurable f) (hi : Integrable f) (hz : ∀ x ≤ 0, f x = 0) :
    (∫ p, Function.uncurry (radial (l := l) f) p ∂ray.prod volume) = (∫ x, f x) ^ (l+1) := by
  rw [integral_prod _ (radialInt l hm hi)]
  exact Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun _ hs => scaleSlice l f hs)
    (translated l hm hi hz)

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

variable {k : ℕ}

lemma kernZero (t : ℝ) : ∀ z ≤ 0, kern t z = 0 :=
  fun _ hz => ite_eq_right (not_lt.mpr hz)

lemma kernM (t : ℝ) : Measurable (kern t) :=
  kernMeas.comp (measurable_const.prodMk measurable_id)

lemma kernIntegral {t : ℝ} (ht : 0 < t) : (∫ z, kern t z) = 2 * arctan (1/t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx =>
    kernZero t x (le_of_not_gt hx)]
  refine Eq.trans ?_ (factor ht)
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => ite_eq_left (show 0 < x from hx)

abbrev pairs (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) := ray.prod volume

def mix (t : ℝ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  t * radial (kern t) p.1 p.2

lemma mixMeas (k : ℕ) : Measurable (Function.uncurry (mix (k := k))) := by
  unfold Function.uncurry mix radial slice
  have : Measurable (fun p : ℝ × ℝ => kern p.1 p.2) := kernMeas
  fun_prop

lemma mixIntegral (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ p, mix t p ∂pairs k) = t * (2 * arctan (1/t))^(k+1) := by
  unfold mix
  rw [integral_const_mul]
  exact congrArg (t * ·) ((radialEq k (kernM t) (kernInt ht) (kernZero t)).trans
    (congrArg (· ^ (k+1)) (kernIntegral ht)))

lemma mixNorm (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ p, ‖mix t p‖ ∂pairs k) = t * (∫ x, ‖kern t x‖)^(k+1) := by
  have e := radialEq k (kernM t).norm (kernInt ht).norm
    (fun x hx => by simp [kernZero t x hx])
  rw [← e, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hp : ∀ᵐ p ∂pairs k, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hp] with p hs
  exact (norm_mul _ _).trans (congrArg₂ (· * ·) (Real.norm_of_nonneg ht.le)
    (radial_norm (kern t) p.2 hs))

lemma mixInt (hk : 6 ≤ k) :
    Integrable (Function.uncurry (mix (k := k))) (ray.prod (pairs k)) := by
  refine (integrable_prod_iff (mixMeas k).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (radialInt k (kernM t) (kernInt ht)).const_mul t
  · refine (normMoment hk).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mixNorm k ht).symm

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

variable {k : ℕ}

def integrated (p : ℝ × (Fin k → ℝ)) := ∫ t in Ioi 0, mix t p

def collapsed (y : Fin k → ℝ) := ∫ s in Ioi 0, integrated (s, y)

lemma integrate (hk : 6 ≤ k) :
    Integrable (collapsed (k := k)) ∧
      (∫ y : Fin k → ℝ, collapsed y) =
        ∫ t in Ioi (0:ℝ), t * (2 * arctan (1/t))^(k+1) := by
  have hi : Integrable integrated (pairs k) := (mixInt hk).integral_prod_right
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ y : Fin k → ℝ, ∫ s, integrated (s, y) ∂ray) = _
  rw [← integral_prod_symm _ hi]
  unfold integrated
  rw [← integral_integral_swap (f := mix (k := k)) (mixInt hk)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => mixIntegral k ht

lemma laplaceAux {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, t * exp (-(t*s))) = 1 / s^2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hs
  rw [show (2:ℝ)-1 = 1 by norm_num, rpow_two, div_pow, one_pow,
    show (2:ℝ) = 1+1 by norm_num, Gamma_add_one (by norm_num), Gamma_one, one_mul, mul_one] at h
  simp_rw [rpow_one, mul_comm s] at h
  exact h

lemma mixPoint (y : Fin k → ℝ) (hx : ∀ i, 0 < vec y i) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    mix t (s, y) =
      ((∏ i, (2 * sin (s * vec y i))) / (s * ∏ i, vec y i)) * (t * exp (-(t*s))) := by
  have h (i : Fin (k+1)) : kern t (s * vec y i) =
      2 * sin (s * vec y i) / (s * vec y i) * exp (-(t * (s * vec y i))) :=
    ite_eq_left (mul_pos hs (hx i))
  have e : (∏ i, exp (-(t * (s * vec y i)))) = exp (-(t*s)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vec_sum, mul_one]
  change t * (s^k * slice (kern t) (s • y) s) = _
  rw [slice_eq]
  simp_rw [h]
  have dp : (∏ i, s * vec y i) = (s^k * s) * ∏ i, vec y i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  rw [Finset.prod_mul_distrib, e, Finset.prod_div_distrib, dp]
  have hn : 0 < ∏ i, vec y i := Finset.prod_pos (fun i _ => hx i)
  field_simp

lemma integratedPoint (y : Fin k → ℝ) (hx : ∀ i, 0 < vec y i) {s : ℝ} (hs : 0 < s) :
    integrated (s,y) = (∏ i, vec y i)⁻¹ *
      ((∏ i, (2 * sin (s * vec y i))) / s^3) := by
  unfold integrated
  simp_rw [mixPoint y hx hs]
  rw [integral_const_mul, laplaceAux hs]
  ring

lemma collapsedEq (y : Fin k → ℝ) :
    collapsed y = if ∀ i, 0 < vec y i then
        (∏ i, vec y i)⁻¹ * ∫ s in Ioi (0:ℝ), (∏ i, (2 * sin (s * vec y i))) / s^3
      else 0 := by
  split
  next hx =>
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => integratedPoint y hx hs
  next hx =>
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h (s : ℝ) (hs : 0 < s) : integrated (s,y) = 0 := by
      have e (t : ℝ) : mix t (s,y) = 0 := by
        change t * (s^k * slice (kern t) (s • y) s) = 0
        rw [slice_eq, Finset.prod_eq_zero (Finset.mem_univ i)
          (kernZero t _ (mul_nonpos_of_nonneg_of_nonpos hs.le hi)), mul_zero, mul_zero]
      simp [integrated, e]
    refine Eq.trans (setIntegral_congr_fun (g := fun _ : ℝ => (0:ℝ)) measurableSet_Ioi
      (fun _ hs => h _ hs)) (integral_zero _ _)

end RFour
end

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace RFour

variable {k : ℕ}

def signedMass (y : Fin k → ℝ) :=
  let x := vec y
  if ∀ i, 0 < x i then
    (∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2) /
      (((k+1).factorial:ℝ) * ∏ i, x i)
  else 0

lemma massEq (hk : 6 ≤ k) (he : Even k) (y : Fin k → ℝ) :
    signedMass y = (2 * (-1:ℝ)^((k-2)/2) / π / (k+1).factorial) * collapsed y := by
  rw [collapsedEq]
  unfold signedMass
  dsimp only
  by_cases hx : ∀ i, 0 < vec y i
  · rw [ite_eq_left hx, ite_eq_left hx, oddFT hk he _ hx (vec_sum y)]
    ring
  rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

theorem conclusion (hk : 6 ≤ k) (he : Even k) :
    Integrable (signedMass (k := k)) ∧
    IntegrableOn (fun z : ℝ => z^k * (cos (z/2) / sin (z/2))^2) (Icc 0 π) ∧
    (∫ y : Fin k → ℝ, signedMass y) = (-1:ℝ)^((k-2)/2) / (π*k.factorial) *
      (∫ z in Icc 0 π, z^k * (cos (z/2) / sin (z/2))^2) := by
  obtain ⟨hc, ec⟩ := integrate hk
  obtain ⟨hp, ep⟩ := moment k hk
  rw [show signedMass (k := k) = fun y =>
    (2 * (-1:ℝ)^((k-2)/2) / π / (k+1).factorial) * collapsed y from funext (massEq hk he)]
  refine ⟨hc.const_mul _, hp, ?_⟩
  rw [integral_const_mul, ec, ep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

end RFour
end

theorem Conjectures.Goldbach.RoughOddSignedFourier : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let v := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2
    let P := fun (k : ℕ) (z : ℝ) => z^k * (Real.cos (z/2) / Real.sin (z/2))^2
    let C := fun k : ℕ => (-1:ℝ)^((k-2)/2) / (Real.pi*k.factorial) *
      (∫ z in Set.Icc 0 Real.pi, P k z)
    ∀ k : ℕ, 6 ≤ k → Even k →
      MeasureTheory.Integrable (mass k 1 (v k)) ∧
      MeasureTheory.IntegrableOn (P k) (Set.Icc 0 Real.pi) ∧
      (∫ y, mass k 1 (v k) y) = C k) := by
  classical
  intro lift mass v P C k hk he
  exact RFour.conclusion hk he
