import Mathlib
import Conjectures.Goldbach.RoughCauchyAdditiveMellinEnergy
import Conjectures.Goldbach.RoughFareyCovarianceOverGcdClasses

/-! A common dyadic dilation budget suffices. The Fourier cutoff is integrated
against the truncated reciprocal kernel before choosing the dilation. The
zero scale absorbs the logarithmic near-field mass, while every other
scale has bounded cost. The covariance and Cauchy inequalities below are
applied to the full sum, so no individual modulus needs its own supremum. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory FC
namespace ZoomPrefix
variable {N q r k : ℕ} {H X h : ℝ}


def J (A : ℝ → ℂ) := ∫ t : ℝ, ‖A t‖^2 / (1+t^2)
def poly (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ n ∈ S, c n * e (f n * t)

@[simp] lemma en (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ea (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma ec : Continuous e := by unfold e; fun_prop

lemma pc (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) :
    Continuous (poly S c f) := by unfold poly e; fun_prop

lemma intP (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) :
    Integrable (fun t => ‖poly S c f t‖^2 / (1+t^2)) := by
  have hh : Continuous (fun t => ‖poly S c f t‖^2 / (1+t^2)) :=
    ((pc _ _ _).norm.pow 2).div (by fun_prop) (fun _ => by positivity)
  apply (integrable_inv_one_add_sq.const_mul ((∑ i ∈ S, ‖c i‖)^2)).mono' hh.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  gcongr
  exact (norm_sum_le _ _).trans (by simp)

lemma subSum (S : Finset ℕ) (g : ℕ → ℂ) :
    (∑ i : Fin S.card, g (S.equivFin.symm i)) = ∑ n ∈ S, g n :=
  (S.equivFin.symm.sum_comp (fun i => g ↑i)).trans (sum_coe_sort S g)

lemma jmono {a b : ℝ → ℂ} (c : ℝ) (hh : ∀ t, ‖a t‖^2 = c * ‖b t‖^2) :
    J a = c * J b := by
  unfold J
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hh, mul_div_assoc])


lemma jpoly (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ)
    (hX : 0 < X) (hh : 1 ≤ H) (hx : ∀ i ∈ S, 0 < x i ∧ x i ≤ X) :
    J (poly S c (fun i => H * (x i / X))) ≤
      12 * X * J (poly S (fun i => c i / ↑(Real.sqrt (x i))) (fun i => H * Real.log (x i))) := by
  let y := fun i => x i / X
  let B := 2 * Real.pi * H
  have hB : 1 ≤ B := by
    unfold B
    nlinarith [Real.pi_gt_three]
  have ys : ∀ i ∈ S, 0 < y i ∧ y i ≤ 1 := by
    intro i hi
    exact ⟨div_pos (hx i hi).1 hX, (div_le_one hX).2 (hx i hi).2⟩
  let u (i : Fin S.card) := (S.equivFin.symm i).val
  have hh1 := Conjectures.Goldbach.RoughCauchyAdditiveMellinEnergy S.card
    (fun i => y (u i)) (fun i => c (u i)) B (by linarith)
    (fun i => ys _ (S.equivFin.symm i).property)
  let E (v : ℝ) := Complex.exp ((v : ℂ) * Complex.I)
  let A (t : ℝ) := ∑ i : Fin S.card, c (u i) * E (B*t*y (u i))
  let M (t : ℝ) := ∑ i : Fin S.card, c (u i) / ↑(Real.sqrt (y (u i))) * E (B*t*Real.log (y (u i)))
  change J A ≤ (10 + 2 / B) * J M at hh1
  have aeq : A = poly S c (fun i => H * (x i / X)) := by
    funext t
    unfold A poly
    rw [← subSum]
    refine sum_congr rfl fun i _ => ?_
    change c (u i) * E _ = c (u i) * E (2 * Real.pi * (H * y (u i) * t))
    rw [show B*t*y (u i) = 2 * Real.pi * (H * y (u i) * t) by unfold B; ring]
  have meq : J M = X * J (poly S (fun i => c i / ↑(Real.sqrt (x i))) (fun i => H * Real.log (x i))) := by
    apply jmono
    intro t
    have hf : M t = (↑(Real.sqrt X) * e (-(H * Real.log X * t))) *
        poly S (fun i => c i / ↑(Real.sqrt (x i))) (fun i => H * Real.log (x i)) t := by
      unfold M poly
      rw [← subSum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hpos := (hx (u i) (S.equivFin.symm i).property).1
      change c (u i) / ↑(Real.sqrt (x (u i) / X)) * E (B * t * Real.log (x (u i) / X)) =
        ↑(Real.sqrt X) * e _ * (c (u i) / ↑(Real.sqrt (x (u i))) * e (H * Real.log (x (u i)) * t))
      rw [Real.sqrt_div hpos.le, Complex.ofReal_div, div_div_eq_mul_div, Real.log_div hpos.ne' hX.ne',
        show B*t*(Real.log (x (u i)) - Real.log X) =
          2 * Real.pi * (-(H * Real.log X * t) + H * Real.log (x (u i)) * t) by unfold B; ring]
      change _ * e (_+_) = _
      rw [ea]
      ring
    rw [hf, norm_mul, norm_mul, en, mul_one, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hX.le]
  rw [aeq, meq] at hh1
  apply hh1.trans
  rw [mul_assoc (12:ℝ)]
  have hj : 2 / B ≤ 2 := (div_le_iff₀ (by linarith : 0 < B)).2 (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hX.le (integral_nonneg (fun _ => by positivity)))


def coef (q a : ℕ) (b : ℕ → ℂ) (n : ℕ) := b n * (e (a * (n : ℝ) / q) - mu q n)
def T (N d : ℕ) := (Icc 1 N).filter fun n => d ∣ n
def wd {r : ℕ} (d : ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) (n : ℕ) :=
  b n * χ ((n / d : ℕ) : ZMod r)

def row (q N r : ℕ) (b : ℕ → ℂ) :=
  if h : 0 < r then
    letI : NeZero r := ⟨h.ne'⟩
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).erase 1,
      ‖∑ n ∈ T N (q / r), wd (q / r) b χ n‖^2) / (r.totient : ℝ)
  else (0 : ℝ)

lemma row_eq (q N r : ℕ) (b : ℕ → ℂ) :
    (row q N r b : ℂ) = V q r (Icc 1 N) b b := by
  unfold row V
  split <;> simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_zero,T, wd, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma cov (b : ℕ → ℂ) (hq : 0 < q) :
    (∑ a ∈ U q, ‖∑ n ∈ Icc 1 N, coef q a b n‖^2) ≤
    (q : ℝ) * ∑ r ∈ q.divisors, row q N r b := by
  let f (r : ℕ) := ∑ a ∈ U r, ‖∑ n ∈ Icc 1 N, coef r a b n‖^2
  have hh : ∀ r, 0 ≤ f r := fun r => sum_nonneg (fun _ _ => sq_nonneg _)
  apply (single_le_sum (f := f) (fun r _ => hh r) (Nat.mem_divisors.mpr ⟨dvd_refl q, hq.ne'⟩)).trans
  apply le_of_eq
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, row_eq]
  refine Eq.trans ?_ (Conjectures.Goldbach.RoughFareyCovarianceOverGcdClasses q (Icc 1 N) b b hq)
  refine sum_congr rfl fun r _ => ?_
  unfold f
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, coef, mul_sub,
    sum_sub_distrib, mu, mul_div_assoc, e]


def twist (b : ℕ → ℂ) (z : ℝ) (n : ℕ) := b n * e (n * z)
def F (b : ℕ → ℂ) (k : ℕ) := poly (Icc 1 k) b (fun n => n)
def R (q N r : ℕ) (b : ℕ → ℂ) (H t : ℝ) := row q N r (twist b (H / N * t)) / (1+t^2)
def M (q N r : ℕ) (b : ℕ → ℂ) (H : ℝ) :=
  if h : 0 < r then
    letI : NeZero r := ⟨h.ne'⟩
    let d := q / r
    let V := fun (χ : DirichletCharacter ℂ r) (t : ℝ) =>
      ∑ n ∈ T N d,
        let m := n / d
        wd d b χ n / (Real.sqrt m : ℂ) * e (H * t * Real.log m)
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).erase 1, J (V χ)) / ((d : ℝ) * r.totient)
  else (0 : ℝ)

def W {r : ℕ} (N d : ℕ) (b : ℕ → ℂ) (H : ℝ) (χ : DirichletCharacter ℂ r) :=
  poly (T N d) (wd d b χ) (fun n => H * ((n : ℝ) / N))

lemma req (b : ℕ → ℂ) (H : ℝ) (hr : 0 < r) [NeZero r] :
    R q N r b H = fun t =>
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).erase 1,
        ‖W N (q / r) b H χ t‖^2 / (1 + t^2)) / (r.totient : ℝ) := by
  funext t
  unfold R row
  rw [dif_pos hr, div_right_comm, sum_div]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  have h1 : (∑ n ∈ T N (q/r), wd (q/r) (twist b (H/N*t)) χ n) = W N (q/r) b H χ t := by
    refine sum_congr rfl fun n _ => ?_
    unfold wd twist
    rw [show (n:ℝ) * (H/N*t) = H * (n/N) * t by ring]
    ring
  rw [h1]

lemma ir (b : ℕ → ℂ) (H : ℝ) (hr : 0 < r) : Integrable (R q N r b H) := by
  letI : NeZero r := ⟨hr.ne'⟩
  rw [req b H hr]
  exact (integrable_finsetSum _ (fun _ _ => intP _ _ _)).div_const _


lemma rbound (b : ℕ → ℂ) (hN : 0 < N) (hh : 1 ≤ H) (hr : r ∈ q.divisors) :
    (∫ t : ℝ, R q N r b H t) ≤ (12 * N : ℝ) * M q N r b H := by
  have hr0 := Nat.pos_of_mem_divisors hr
  letI : NeZero r := ⟨hr0.ne'⟩
  let d := q/r
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)
    (Nat.mem_divisors.mp hr).1) hr0
  have dp : (0:ℝ) < d := by positivity
  have np : (0:ℝ) < N := by positivity
  rw [req b H hr0, integral_div]
  let C := (univ : Finset (DirichletCharacter ℂ r)).erase 1
  have ii : ∀ χ ∈ C, Integrable (fun t => ‖W N d b H χ t‖^2 / (1+t^2)) :=
    fun χ _ => intP _ _ _
  rw [integral_finsetSum _ ii]
  unfold M
  rw [dif_pos hr0]
  dsimp only

  have hh2 (x y : ℝ) : (12 * N : ℝ) * (x / (d * y)) = 12 * ((N:ℝ)/d) * x / y := by ring
  rw [hh2, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun χ _ => ?_
  let x (n : ℕ) := ((n / d : ℕ) : ℝ)
  have xe (n : ℕ) (hn : n ∈ T N d) : x n = (n : ℝ)/d :=
    Nat.cast_div_charZero (mem_filter.mp hn).2
  have xh (n : ℕ) (hn : n ∈ T N d) : 0 < x n ∧ x n ≤ (N:ℝ)/d := by
    rw [xe _ hn]
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have nn : 0 < n := h1
    exact ⟨by positivity, by gcongr⟩
  have eq : W N d b H χ = poly (T N d) (wd d b χ) (fun n => H * (x n / ((N:ℝ)/d))) := by
    funext t
    unfold W poly
    apply sum_congr rfl
    intro n hn
    dsimp only
    rw [xe _ hn, div_div_div_cancel_right₀ dp.ne']
  rw [eq]
  refine (jpoly (T N d) (wd d b χ) x (by positivity : (0:ℝ) < N / d) hh xh).trans_eq ?_
  apply congrArg (fun x : ℝ => 12 * ((N:ℝ)/d) * x)
  apply congrArg J
  funext t
  unfold poly x
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [mul_right_comm H _ t]


def K (b : ℕ → ℂ) (N : ℕ) (z : ℝ) := J fun t => F b N (z*t)

lemma iF (b : ℕ → ℂ) (N : ℕ) (z : ℝ) :
    Integrable (fun t => ‖F b N (z*t)‖^2 / (1+t^2)) := by
  have he : (fun t => F b N (z*t)) = poly (Icc 1 N) b (fun n => n * z) := by
    funext t
    simp only [F, poly, mul_assoc]
  simp_rw [show ∀ t, F b N (z*t) = _ from congrFun he]
  exact intP _ _ _

lemma kbound (b : ℕ → ℂ) (hN : 0 < N) (hh : 1 ≤ H) (hq : 0 < q) :
    (∑ a ∈ U q, K (coef q a b) N (H / N)) ≤
      q * (12 * N : ℝ) * ∑ r ∈ q.divisors, M q N r b H := by
  have ii : ∀ a ∈ U q, Integrable (fun t => ‖F (coef q a b) N (H/N*t)‖^2 / (1+t^2)) :=
    fun a _ => iF _ _ _
  have jj : ∀ r ∈ q.divisors, Integrable (R q N r b H) :=
    fun r hr => ir _ _ (Nat.pos_of_mem_divisors hr)
  unfold K J
  rw [← integral_finsetSum _ ii]
  calc
    _ ≤ ∫ t, (q : ℝ) * ∑ r ∈ q.divisors, R q N r b H t := by
      refine integral_mono (integrable_finsetSum _ ii) ((integrable_finsetSum _ jj).const_mul _) ?_
      intro t
      have hh1 := div_le_div_of_nonneg_right (cov (N:=N) (twist b (H/N*t)) hq)
        (show (0:ℝ) ≤ 1+t^2 by positivity)
      rw [sum_div, mul_div_assoc, sum_div] at hh1
      apply le_trans _ hh1
      refine sum_le_sum fun a _ => le_of_eq ?_
      have eqa : F (coef q a b) N (H/N*t) = ∑ n ∈ Icc 1 N, coef q a (twist b (H/N*t)) n := by
        unfold F poly
        apply sum_congr rfl
        intro n _
        unfold coef twist
        ring
      rw [eqa]
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ jj, mul_assoc (q:ℝ), mul_sum _ _ (12 * (N:ℝ))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr => rbound (q:=q) b hN hh hr)) (by positivity)


open intervalIntegral

def D (k : ℕ) (u : ℝ) := ∑ n ∈ Icc 1 k, e (n * u)
def w (N : ℕ) (u : ℝ) := 1 / ((N:ℝ)⁻¹ + |u|)

lemma gbound (u : ℝ) (hu : |u| ≤ 1/2) : 4 * |u| ≤ ‖e u - 1‖ := by
  unfold e
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have hp := Real.pi_pos
  have hv := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg u))
    (show Real.pi * |u| ≤ Real.pi / 2 by nlinarith)
  rw [show 2 / Real.pi * (Real.pi * |u|) = 2 * |u| by field_simp] at hv
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hv ⊢
    linarith [le_abs_self (Real.sin (Real.pi * u))]
  · rw [abs_of_nonpos h, mul_neg Real.pi, Real.sin_neg] at hv
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.sin (Real.pi * u))]

lemma dg (u : ℝ) (k : ℕ) : D k u * (e u - 1) =
    e ((k+1:ℕ) * u) - e (1*u) := by
  let f (n : ℕ) := e (n * u)
  have ht := sum_Ico_sub f (show 1 ≤ k+1 by omega)
  rw [show Ico 1 (k+1) = Icc 1 k by ext; simp [Nat.lt_succ_iff]] at ht
  unfold D
  rw [sum_mul]
  refine Eq.trans ?_ (ht.trans ?_)
  · apply sum_congr rfl
    intro i _
    simp only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ea, mul_sub, mul_one]
  · simp [f]

lemma db (hn : 0 < N) (hk : k ≤ N) (u : ℝ) (hu : |u| ≤ 1/2) :
    ‖D k u‖ ≤ 2 * w N u := by
  have hp : (0:ℝ) < N := by positivity
  have ht : ‖D k u‖ ≤ (N:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa [Nat.card_Icc] using (show (k:ℝ) ≤ (N:ℝ) by exact_mod_cast hk)
  have he := mul_le_mul_of_nonneg_left (gbound u hu) (norm_nonneg (D k u))
  rw [← norm_mul, dg] at he
  have hf := he.trans (norm_sub_le _ _)
  rw [en, en] at hf
  unfold w
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_add, ← div_eq_mul_inv]
  linarith [(div_le_one hp).2 ht]


lemma orth (m n : ℕ) :
    (∫ u in (-(1/2:ℝ))..(1/2:ℝ), e (((m:ℝ)-n)*u)) = if m = n then 1 else 0 := by
  split
  · subst m
    simp [e]
    <;> norm_num
  next hn =>
    let c := (((m:ℂ)-n) * (2 * Real.pi * Complex.I))
    have hc : c ≠ 0 := by
      have hn' : (m:ℂ) ≠ n := by exact_mod_cast hn
      exact mul_ne_zero (sub_ne_zero.mpr hn') (mul_ne_zero (by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    have he : Complex.exp c = 1 := by
      simpa only [c, Int.cast_sub, Int.cast_natCast] using Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-n)
    have eq : (fun u => e (((m:ℝ)-n)*u)) = fun u : ℝ => Complex.exp (c * u) := by
      funext u
      unfold e c
      congr 1
      push_cast
      ring
    rw [eq, integral_exp_mul_complex hc,
        show c * (↑(1/2:ℝ) : ℂ) = c * (↑(-(1/2:ℝ)) : ℂ) + c by push_cast; ring,
        Complex.exp_add, he, mul_one, sub_self, zero_div]

lemma fc (b : ℕ → ℂ) (k : ℕ) : Continuous (F b k) := pc _ _ _
lemma dc (k : ℕ) : Continuous (D k) := by unfold D e; fun_prop
lemma convolution (b : ℕ → ℂ) (β : ℝ) (hk : k ≤ N) :
    (∫ u in (-(1/2:ℝ))..(1/2:ℝ), D k u * F b N (β-u)) = F b k β := by
  have step (m : ℕ) (hm : m ∈ Icc 1 k) :
      (∫ u in (-(1/2:ℝ))..(1/2:ℝ), e (m * u) * F b N (β-u)) = b m * e (m * β) := by
    have eq : (fun u => e (m * u) * F b N (β-u)) =
        fun u => ∑ n ∈ Icc 1 N, b n * e (n * β) * e (((m:ℝ)-n)*u) := by
      funext u
      unfold F poly
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [mul_assoc (b n), ← ea, show n * β + ((m:ℝ)-n)*u = m*u+n*(β-u) by ring,ea]
      ring
    rw [eq,intervalIntegral.integral_finsetSum (fun n _ => Continuous.intervalIntegrable (by unfold e; fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, orth, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos (Icc_subset_Icc le_rfl hk hm)]
  simp_rw [D, sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by unfold F poly e; fun_prop) _ _)]
  exact sum_congr rfl step


def L (N : ℕ) := 1 + Real.log N

lemma lp (hn : 0 < N) : 1 ≤ L N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold L
  linarith [Real.log_nonneg h1]

lemma wp (N : ℕ) (u : ℝ) : 0 ≤ w N u := by unfold w; positivity
lemma wc (hn : 0 < N) : Continuous (w N) := by
  have ha : Continuous (fun x : ℝ => (N:ℝ)⁻¹ + |x|) := continuous_const.add continuous_abs
  exact continuous_const.div ha (fun x => (show 0 < (N:ℝ)⁻¹ + |x| by positivity).ne')


lemma mass (hn : 0 < N) : (∫ u in (-3:ℝ)..3, w N u) ≤ 8 * L N := by
  have hc := wc hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by positivity
  have he : (∫ u in (-3:ℝ)..0, w N u) = ∫ u in (0:ℝ)..3, w N u := by
    have hu := integral_comp_neg (a := 0) (b := 3) (w N)
    simpa only [w, abs_neg, neg_zero] using hu.symm
  have hg : (∫ u in (0:ℝ)..3, w N u) = Real.log ((N:ℝ)⁻¹ + 3) + Real.log N := by
    trans ∫ u in (0:ℝ)..3, 1 / ((N:ℝ)⁻¹ + u)
    · apply integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [w, abs_of_nonneg hu.1]
    rw [integral_comp_add_left (fun x : ℝ => 1 / x), add_zero,
        integral_one_div_of_pos (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_inv, sub_neg_eq_add]
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-3) 0) (hc.intervalIntegrable 0 3),
    he, hg]
  unfold L
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ)⁻¹ + 3), Real.log_nonneg h1,
    inv_le_one_of_one_le₀ h1]

lemma wm (hn : 0 < N) {a b : ℝ} (ha : -3 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    (∫ x in a..b, w N x) ≤ 8 * L N :=
  (integral_mono_interval ha hab hb (Filter.Eventually.of_forall (wp N))
    ((wc hn).intervalIntegrable _ _)).trans (mass hn)


lemma fourYoung {a d v l w : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hl : 0 < l)
    (hw : 0 ≤ w) (hd : d ≤ 2 * w) :
    (16*l*a) * (d * v) ≤ w * a^2 + (16*l)^2 * (w * v^2) := by
  calc
    _ ≤ (16*l*a) * (2*w*v) := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hw (sq_nonneg (a-16*l*v))]

lemma point (b : ℕ → ℂ) (hn : 0 < N) (hk : k ≤ N) {β : ℝ} (hb : |β| ≤ 1) :
    ‖F b k β‖^2 ≤ (32 * L N) * ∫ z in (-2:ℝ)..2, w N (β-z) * ‖F b N z‖^2 := by
  let a := ‖F b k β‖
  let l := L N
  have ha : 0 ≤ a := norm_nonneg _
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) (lp hn)
  have hc := wc hn
  have h0 : -(1/2:ℝ) ≤ 1/2 := by norm_num
  let Y := fun z => w N (β-z) * ‖F b N z‖^2
  have yc : Continuous Y := (hc.comp (continuous_const.sub continuous_id')).mul ((fc _ _).norm.pow 2)
  have wy : Continuous (fun u => w N u * ‖F b N (β-u)‖^2) :=
    hc.mul (by unfold F poly e; fun_prop)
  have hy : (∫ u in (-(1/2:ℝ))..(1/2:ℝ), w N u * ‖F b N (β-u)‖^2) ≤
      ∫ z in (-2:ℝ)..2, Y z := by
    have he : (fun u => w N u * ‖F b N (β-u)‖^2) = fun u => Y (β-u) := by
      simp only [Y, sub_sub_cancel]
    rw [he, integral_comp_sub_left]
    have hx := abs_le.mp hb
    exact integral_mono_interval (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
      (Filter.Eventually.of_forall fun _ => mul_nonneg (wp _ _) (sq_nonneg _)) (yc.intervalIntegrable _ _)
  have h1 : (16*l*a)*a ≤ (8*l) * a^2 + (16*l)^2 * ∫ z in (-2:ℝ)..2, Y z := by
    have hj : a ≤ ∫ u in (-(1/2:ℝ))..(1/2:ℝ), ‖D k u * F b N (β-u)‖ := by
      unfold a
      rw [← convolution b β hk]
      exact intervalIntegral.norm_integral_le_integral_norm h0
    apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 16*l*a)).trans
    rw [← intervalIntegral.integral_const_mul]
    let X (u : ℝ) := w N u * a^2
    let Z (u : ℝ) := (16*l)^2 * (w N u * ‖F b N (β-u)‖^2)
    have cx : Continuous X := hc.mul continuous_const
    have cz : Continuous Z := continuous_const.mul wy
    have hj' : (∫ u in (-(1/2:ℝ))..(1/2:ℝ), X u + Z u) ≤
        8*l * a^2 + (16*l)^2 * ∫ z in (-2:ℝ)..2, Y z := by
      rw [intervalIntegral.integral_add (cx.intervalIntegrable _ _) (cz.intervalIntegrable _ _)]
      unfold X Z
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (wm hn (by norm_num) h0 (by norm_num)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
    apply le_trans _ hj'
    apply intervalIntegral.integral_mono_on h0 (Continuous.intervalIntegrable (by unfold D F poly e; fun_prop) _ _)
      ((cx.add cz).intervalIntegrable _ _)
    intro u hu
    rw [norm_mul]
    exact fourYoung ha (norm_nonneg _) hl (wp _ _) (db hn hk u (abs_le.mpr hu))
  change a^2 ≤ 32*l * ∫ z in (-2:ℝ)..2, Y z
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 8*l)
  linarith only [h1]


def I (N : ℕ) := range (Nat.log 2 (2*N) + 1)
def s (i : ℕ) := (2:ℝ)^i
def cost (N i : ℕ) := 1 + if i = 0 then L N else 0

lemma cs (hn : 0 < N) (i : ℕ) : 1 ≤ cost N i := by
  unfold cost
  split <;> linarith [lp hn]

lemma scale (hn : 0 < N) {i : ℕ} : i ∈ I N ↔ s i ≤ 2 * N := by
  rw [I, mem_range, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by decide) (by omega)]
  unfold s
  norm_cast

lemma costs (hn : 0 < N) : (∑ i ∈ I N, cost N i) ≤ 4 * L N := by
  have h0 : 0 ∈ I N := by simp [I]
  let m := Nat.log 2 (2*N)
  have hp : s m ≤ 2 * N := (scale hn).mp (by simp [I,m])
  have hh := Real.log_le_log (by unfold s; positivity) hp
  rw [s, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hh
  have aux : (m:ℝ) ≤ 2 * (1 + Real.log N) := by
    have ha : 0 ≤ (m:ℝ) := by positivity
    nlinarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold cost
  rw [sum_add_distrib, sum_ite_eq', if_pos h0, sum_const, nsmul_eq_mul, mul_one, I, card_range]
  change ((m+1:ℕ) : ℝ) + L N ≤ _
  push_cast
  unfold L at *
  linarith [Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)]

def invBell (h : ℝ) (i : ℕ) (z : ℝ) := (s i)⁻¹ / (1 + (z / (s i * h))^2)

lemma bellLower {i : ℕ} (hh : 0 < h) {z : ℝ} (hz : |z| ≤ 2 * s i * h) :
    (s i)⁻¹ ≤ 5 * invBell h i z := by
  have hs : 0 < s i := by unfold s; positivity
  have hzz : |z / (s i * h)| ≤ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hs hh), div_le_iff₀ (by positivity), ← mul_assoc]
    exact hz
  have ha := sq_le_sq.mpr (show |z/(s i*h)| ≤ |(2:ℝ)| by simpa using hzz)
  unfold invBell
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm 5]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


def slice (N : ℕ) (h z : ℝ) := ∫ x in -h..h, w N (x-z)

lemma singleSlice (hn : 0 < N) (h1 : 0 < h) (h2 : h ≤ 1) (h3 : 1 ≤ h * N)
    {z : ℝ} (hz : |z| ≤ 2) : ∃ i ∈ I N, slice N h z ≤ 40 * (cost N i * invBell h i z) := by
  have hp : (0:ℝ) < N := by positivity
  have hl : 0 ≤ L N := by linarith [lp hn]
  by_cases hz' : |z| ≤ 2*h
  · refine ⟨0, by simp [I], ?_⟩
    unfold slice
    rw [intervalIntegral.integral_comp_sub_right]
    have ha := abs_le.mp hz
    apply (wm hn (by linarith [ha.2]) (by linarith) (by linarith [ha.1])).trans
    have hw := bellLower (i:=0) h1 (show |z| ≤ 2*s 0*h by simpa [s] using hz')
    rw [show s 0 = 1 by simp [s], inv_one] at hw
    simp only [cost, if_true]
    nlinarith [mul_le_mul_of_nonneg_left hw hl]
  obtain ⟨i, hle, hlt⟩ := exists_nat_pow_near (show 1 ≤ |z|/h from (one_le_div h1).mpr (by linarith))
    (by norm_num : (1:ℝ) < 2)
  have hp' : 0 < s i := by unfold s; positivity
  have hle' : s i * h ≤ |z| := (le_div_iff₀ h1).mp hle
  rw [pow_succ, div_lt_iff₀ h1, mul_comm _ (2:ℝ)] at hlt
  have hi : i ∈ I N := (scale hn).mpr (by
    apply le_of_mul_le_mul_right _ h1
    linarith)
  refine ⟨i, hi, ?_⟩
  have zd : 0 < |z| := by linarith
  have hb : slice N h z ≤ ∫ _x in -h..h, 2 / |z| := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (((wc hn).comp (continuous_id'.sub continuous_const)).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    have hx' : |x| ≤ h := abs_le.mpr hx
    change 1 / ((N:ℝ)⁻¹ + |x-z|) ≤ 2 / |z|
    rw [div_le_div_iff₀ (by positivity) zd]
    have ht := abs_sub_abs_le_abs_sub z x
    rw [abs_sub_comm z x] at ht
    linarith [show 0 ≤ (N:ℝ)⁻¹ by positivity]
  apply hb.trans
  rw [intervalIntegral.integral_const, smul_eq_mul]
  calc
    _ ≤ 4 * (s i)⁻¹ := by
      field_simp
      linarith
    _ ≤ _ := by
      have hh := bellLower (i:=i) h1 hlt.le
      have hn' : 0 ≤ invBell h i z := by unfold invBell; positivity
      nlinarith [mul_le_mul_of_nonneg_right (cs hn i) hn']

lemma sliceBound (hn : 0 < N) (h1 : 0 < h) (h2 : h ≤ 1) (h3 : 1 ≤ h * N)
    {z : ℝ} (hz : |z| ≤ 2) :
    slice N h z ≤ 40 * ∑ i ∈ I N, cost N i * invBell h i z := by
  obtain ⟨i,hi,he⟩ := singleSlice hn h1 h2 h3 hz
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 40)
  apply single_le_sum _ hi
  intro j _
  have hl := cs hn j
  exact mul_nonneg (by linarith) (by unfold invBell s; positivity)


lemma bellc (h : ℝ) (i : ℕ) : Continuous (invBell h i) :=
  continuous_const.div (continuous_const.add (((continuous_id').div_const _).pow 2))
    (fun z => (show 0 < 1 + (z / (s i * h))^2 by positivity).ne')

lemma bellInt (hh : 0 < h) (i N : ℕ) (b : ℕ → ℂ) :
    (∫ z in (-2:ℝ)..2, invBell h i z * ‖F b N z‖^2) ≤
      h * K b N (s i * h) := by
  have hs : 0 < s i := by unfold s; positivity
  let r := s i * h
  have hr : 0 < r := mul_pos hs hh
  let g := fun t => ‖F b N (r*t)‖^2 / (1+t^2)
  have he : (fun z => invBell h i z * ‖F b N z‖^2) =
      fun z => (s i)⁻¹ * g (r⁻¹*z) := by
    funext z
    dsimp only [invBell, g]
    rw [mul_inv_cancel_left₀ hr.ne', inv_mul_eq_div r z, div_mul_eq_mul_div, mul_div_assoc]
  rw [he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hr.ne'), inv_inv, smul_eq_mul,
    ← mul_assoc]
  have he' : (s i)⁻¹ * r = h := inv_mul_cancel_left₀ hs.ne' _
  rw [he', intervalIntegral.integral_of_le (by
    apply mul_le_mul_of_nonneg_left (by norm_num : (-2:ℝ) ≤ 2)
    positivity)]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (fun _ => by dsimp [g]; positivity)) (iF b N r)) hh.le


def MaxSq (b : ℕ → ℂ) (N : ℕ) (β : ℝ) :=
  (range (N+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => ‖F b k β‖^2)
def total (b : ℕ → ℂ) (N : ℕ) (h : ℝ) := ∫ β in -h..h, MaxSq b N β

lemma mc (b : ℕ → ℂ) (N : ℕ) : Continuous (MaxSq b N) := by
  have hh : (range (N+1)).Nonempty := ⟨0, by simp⟩
  have he : MaxSq b N = (range (N+1)).sup' hh (fun k β => ‖F b k β‖^2) := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Continuous.finset_sup' hh (fun k _ => ((fc b k).norm.pow 2))

lemma fubini (b : ℕ → ℂ) (hn : 0 < N) (h1 : 0 < h) (h2 : h ≤ 1) (h3 : 1 ≤ h * N) :
    total b N h ≤ 32 * L N * (40 * ∫ z in (-2:ℝ)..2,
      ∑ i ∈ I N, cost N i * (invBell h i z * ‖F b N z‖^2)) := by
  let f := fun β z : ℝ => w N (β-z) * ‖F b N z‖^2
  have hf : Continuous (Function.uncurry f) := by
    exact ((wc hn).comp (continuous_fst.sub continuous_snd)).mul
      (((fc b N).comp continuous_snd).norm.pow 2)
  let S := Set.Ioc (-h) h
  let T := Set.Ioc (-2:ℝ) 2
  have int : Integrable (Function.uncurry f)
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact
      ((isCompact_Icc (a:=-h) (b:=h)).prod (isCompact_Icc (a:=(-2:ℝ)) (b:=2)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hh : -h ≤ h := by linarith
  have tt : (-2:ℝ) ≤ 2 := by norm_num
  have hc : Continuous (fun z => ∑ i ∈ I N, cost N i * (invBell h i z * ‖F b N z‖^2)) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul ((bellc h i).mul ((fc b N).norm.pow 2)))
  have hl : 0 ≤ 32 * L N := by linarith [lp hn]
  unfold total
  rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le tt]
  calc
    _ ≤ (32 * L N) * ∫ β in S, ∫ z in T, f β z := by
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_mono_on ((mc b N).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (int.integral_prod_left.const_mul _) measurableSet_Ioc
      intro β hβ
      have he : |β| ≤ 1 := (abs_le.mpr (show -h ≤ β ∧ β ≤ h from ⟨hβ.1.le,hβ.2⟩)).trans h2
      apply (sup'_le_iff _ _).mpr
      intro k hk
      have hh1 := point b hn (Nat.lt_succ_iff.mp (mem_range.mp hk)) he
      rw [intervalIntegral.integral_of_le tt] at hh1
      exact hh1
    _ ≤ _ := by
      rw [MeasureTheory.integral_integral_swap int]
      apply mul_le_mul_of_nonneg_left _ hl
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_mono_on int.integral_prod_right
        ((continuous_const.mul hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
      intro z hz
      have hz' : |z| ≤ 2 := abs_le.mpr ⟨hz.1.le,hz.2⟩
      change (∫ β in S, w N (β-z) * ‖F b N z‖^2) ≤ _
      rw [MeasureTheory.integral_mul_const]
      have hb := sliceBound hn h1 h2 h3 hz'
      unfold slice at hb
      rw [intervalIntegral.integral_of_le hh] at hb
      refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
      rw [mul_assoc, sum_mul]
      simp only [mul_assoc, Pi.mul_apply]


lemma maxest (b : ℕ → ℂ) (hn : 0 < N) (h1 : 0 < h) (h2 : h ≤ 1) (h3 : 1 ≤ h * N) :
    total b N h ≤ (1280 * L N) * ∑ i ∈ I N, cost N i * (h * K b N (s i * h)) := by
  have hl : 0 ≤ L N := by linarith [lp hn]
  apply (fubini b hn h1 h2 h3).trans
  rw [← mul_assoc,show 32 * L N * 40 = 1280 * L N by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi (i : ℕ) (_ : i ∈ I N) : IntervalIntegrable
      (fun z => cost N i * (invBell h i z * ‖F b N z‖^2)) volume (-2) 2 :=
    (continuous_const.mul ((bellc h i).mul ((fc b N).norm.pow 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  apply sum_le_sum
  intro i _
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (bellInt h1 i N b) (by linarith [cs hn i])

lemma qest (b : ℕ → ℂ) (hn : 0 < N) (h1 : 1 ≤ H) (h2 : H ≤ N) (hq : 0 < q) :
    (∑ a ∈ U q, total (coef q a b) N (H/N)) ≤
      (15360 * L N) * ∑ i ∈ I N, cost N i * (q * H * ∑ r ∈ q.divisors, M q N r b (s i * H)) := by
  have hp : (0:ℝ) < N := by positivity
  have hh : 0 < H := by linarith
  have hl : 0 ≤ L N := by linarith [lp hn]
  have hd : 1 ≤ H/N*N := by rw [div_mul_cancel₀ _ hp.ne']; exact h1
  refine (sum_le_sum (s:=U q) (fun a _ =>
    maxest (coef q a b) hn (div_pos hh hp) ((div_le_one hp).mpr h2) hd)).trans ?_
  rw [← mul_sum, sum_comm, show 15360 * L N = 1280 * L N * 12 by ring, mul_assoc (1280 * L N), mul_sum _ _ 12]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, ← mul_sum, ← mul_div_assoc]
  have hs : 1 ≤ s i := one_le_pow₀ (by norm_num)
  have hh' : 1 ≤ s i * H := one_le_mul_of_one_le_of_one_le hs h1
  have hc : 0 ≤ cost N i := by linarith [cs hn i]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kbound b hn hh' hq)
    (div_pos hh hp).le) hc).trans_eq ?_
  field_simp

end ZoomPrefix
end

open Finset MeasureTheory
open ZoomPrefix FC in
theorem Conjectures.Goldbach.RoughAdaptiveFareyMaximalPrefixEnergy : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (U : Finset ℕ) (H w : ℕ → ℝ) (b : ℕ → ℕ → ℂ) (B : ℝ),
      2 ≤ N → 0 ≤ B →
      (∀ q ∈ U, 1 ≤ q ∧ 1 ≤ H q ∧ H q ≤ (N : ℝ) ∧ 0 ≤ w q) →
    let M := fun (q r : ℕ) (s : ℝ) =>
      if h : 0 < r then
        letI : NeZero r := ⟨h.ne'⟩
        let d := q / r
        let V := fun (χ : DirichletCharacter ℂ r) (t : ℝ) =>
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n),
            let m := n / d
            b q n * χ (m : ZMod r) / (Real.sqrt m : ℂ) * e (s * H q * t * Real.log m)
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).erase 1,
          ∫ t : ℝ, ‖V χ t‖^2 / (1 + t^2)) / ((d : ℝ) * r.totient)
      else (0 : ℝ)
    let A := fun (q a k : ℕ) (β : ℝ) =>
      ∑ n ∈ Finset.Icc 1 k,
        let h := q / Nat.gcd n q
        b q n * (e ((a : ℝ) * n / q) -
          ((ArithmeticFunction.moebius h : ℝ) : ℂ) / (h.totient : ℂ)) * e ((n : ℝ) * β)
    let X := fun (q a : ℕ) (β : ℝ) =>
      (Finset.range (N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => ‖A q a k β‖^2)
    (∀ s : ℝ, 1 ≤ s → s ≤ 4 * (N : ℝ) →
      (∑ q ∈ U, w q * q * H q * ∑ r ∈ q.divisors, M q r s) ≤ B) →
    (∑ q ∈ U, w q * ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∫ β in (-(H q) / N)..(H q / N), X q a β) ≤ C * (1 + Real.log N)^2 * B) := by
  classical
  refine ⟨61440, by norm_num, ?_⟩
  intro N U' H w' b B hN hB ht
  dsimp only
  intro hb
  have hn : 0 < N := by omega
  have hl : 0 ≤ L N := by linarith [lp hn]
  have hm (v : ℝ) (hv : 1 ≤ v) (hu : v ≤ 4*N) :
      (∑ q ∈ U', w' q * q * H q * ∑ r ∈ q.divisors, M q N r (b q) (v * H q)) ≤ B := hb v hv hu
  have hx (q : ℕ) (hq : q ∈ U') :=
    mul_le_mul_of_nonneg_left
      (qest (b q) hn (ht q hq).2.1 (ht q hq).2.2.1 (ht q hq).1) (ht q hq).2.2.2
  simp only [neg_div]
  change (∑ q ∈ U', w' q * ∑ a ∈ U q, total (coef q a (b q)) N (H q/N)) ≤
    61440 * (L N)^2 * B
  apply (sum_le_sum hx).trans
  simp only [mul_left_comm (w' _) (15360 * L N), ← mul_sum]
  calc
    _ = (15360 * L N) * ∑ i ∈ I N, cost N i *
        ∑ q ∈ U', w' q * q * H q * ∑ r ∈ q.divisors, M q N r (b q) (s i * H q) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (15360 * L N) * ∑ i ∈ I N, cost N i * B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hm (s i) (one_le_pow₀ (by norm_num)) (by linarith [(scale hn).mp hi])) (by linarith [cs hn i])
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (costs hn) hB)
        (by positivity : 0 ≤ 15360 * L N)).trans_eq ?_
      ring
