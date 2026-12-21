import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Power
import Mathlib

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

variable {K p : ℕ} {s : ℂ}

lemma geom_h_pos (hK : 2 ≤ K) : 0 < h K :=
  Real.log_pos (by exact_mod_cast (show 1 < K by omega))

lemma fac_norm_formula (K p : ℕ) (s : ℂ) :
    ‖fac K p s‖ = Real.exp (-s.re * y K p) / Real.sqrt p := by
  rw [fac, norm_div, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma fac_norm_sq (hK : 2 ≤ K) (hp : p.Prime) (s : ℂ) :
    ‖fac K p s‖ ^ 2 = (p : ℝ) ^ (-1 - 2 * s.re / h K : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh := geom_h_pos hK
  rw [fac_norm_formula, div_pow, Real.sq_sqrt hp0.le, Real.rpow_def_of_pos hp0,
    sq, ← Real.exp_add]
  conv_lhs => rhs; rw [← Real.exp_log hp0]
  unfold y
  rw [← Real.exp_sub]
  congr 1
  ring

lemma fac_norm_lt_one (hK : 2 ≤ K) (hp : p.Prime) (hs : 1 ≤ s.re) :
    ‖fac K p s‖ < 1 := by
  have hy := div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p))
    (geom_h_pos hK).le
  rw [fac_norm_formula]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    ((EulerTail.radius_le hp.two_le).trans_lt (by norm_num))
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy)

lemma geom_sub_ne_zero {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ < 1) :
    1 - w*z ≠ 0 := by
  have hlt : ‖w*z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt hz
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hlt
  exact lt_irrefl _ hlt

lemma prodL_factor_ne_zero (hK : 2 ≤ K) (hp : p.Prime) (x : X K) (hs : 1 ≤ s.re) :
    1 - mult K x p * fac K p s ≠ 0 :=
  geom_sub_ne_zero (norm_mult K x p).le (fac_norm_lt_one hK hp hs)

lemma prodL_ne_zero (hK : 2 ≤ K) (x : X K) (hs : 1 ≤ s.re) :
    prodL K x s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp =>
    inv_ne_zero (prodL_factor_ne_zero hK (Nat.prime_of_mem_primesLE hp) x hs)

lemma D_ne_zero (hK : 2 ≤ K) (x : X K) : D K x ≠ 0 :=
  prodL_ne_zero hK x (by simp)

lemma geom_continuous_fac (K p : ℕ) : Continuous (fac K p) := by
  unfold fac
  fun_prop

lemma continuousAt_prodL (hK : 2 ≤ K) (x : X K) (hs : 1 ≤ s.re) :
    ContinuousAt (fun q : X K × ℂ => prodL K q.1 q.2) (x,s) := by
  unfold prodL ContinuousAt
  apply tendsto_finsetProd
  intro p hp
  exact (continuous_const.sub (((continuous_mult K p).comp continuous_fst).mul
    ((geom_continuous_fac K p).comp continuous_snd))).continuousAt.inv₀
      (prodL_factor_ne_zero hK (Nat.prime_of_mem_primesLE hp) x hs)

lemma continuousOn_prodL (hK : 2 ≤ K) :
    ContinuousOn (fun q : X K × ℂ => prodL K q.1 q.2) {q | 1 ≤ q.2.re} :=
  fun q hq => (continuousAt_prodL hK q.1 (s := q.2) hq).continuousWithinAt

lemma continuous_prodL (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    Continuous (fun x : X K => prodL K x s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuousAt_prodL hK x hs).comp (f := fun t => (t,s))
    (continuous_id.prodMk continuous_const).continuousAt

lemma continuous_D (hK : 2 ≤ K) : Continuous (D K) :=
  continuous_prodL hK (by simp)

lemma integrable_prodL_norm_sq (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    Integrable (fun x => ‖prodL K x s‖ ^ 2) (μ K) :=
  ((continuous_prodL hK hs).norm.pow 2).integrableOn_Icc

lemma integrable_D_inv_norm_sq (hK : 2 ≤ K) :
    Integrable (fun x => ‖(D K x)⁻¹‖ ^ 2) (μ K) :=
  (((continuous_D hK).inv₀ (D_ne_zero hK)).norm.pow 2).integrableOn_Icc


lemma integral_phase_re {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|)) :
    (∫ x in Set.Icc (0 : ℝ) 1, (g (e (2 * Real.pi * x))).re) = (g 0).re := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun w => (g w).re)
      (Metric.closedBall 0 |(1 : ℝ)|) := fun w hw => (hg w hw).harmonicAt_re
  let f : ℝ → ℝ := fun θ => (g (circleMap 0 1 θ)).re
  have hid (x : ℝ) : (g (e (2 * Real.pi * x))).re = f (2 * Real.pi * x) := by
    simp [f, circleMap, e, mul_comm Complex.I]
  simp_rw [hid]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f Real.two_pi_pos.ne', mul_zero, mul_one]
  exact hh.circleAverage_eq

lemma integral_phase_denom_sq (z : ℂ) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖1 - e (2 * Real.pi * x) * z‖ ^ 2) =
      1 + ‖z‖ ^ 2 := by
  let g : ℂ → ℂ := fun w => 1 + (‖z‖ ^ 2 : ℝ) - 2 * (w*z)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|) := by
    unfold g
    fun_prop
  have hid (x : ℝ) :
      ‖1 - e (2 * Real.pi * x) * z‖ ^ 2 = (g (e (2 * Real.pi * x))).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq (e _ * z),
      norm_mul, EulerTail.norm_e]
    simp [g, -Complex.ofReal_pow]
  simp_rw [hid]
  rw [integral_phase_re hg]
  simp [g, -Complex.ofReal_pow]

lemma integral_phase_geom_sq {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖(1 - e (2 * Real.pi * x) * z)⁻¹‖ ^ 2) =
      (1 - ‖z‖ ^ 2)⁻¹ := by
  let g : ℂ → ℂ := (fun w : ℂ => 1 + w*z) / (fun w : ℂ => 1 - w*z)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|) := by
    intro w hw
    have ha : AnalyticAt ℂ (fun v : ℂ => 1 + v*z) w := by fun_prop
    have hb : AnalyticAt ℂ (fun v : ℂ => 1 - v*z) w := by fun_prop
    have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    exact ha.div hb (geom_sub_ne_zero hw1 hz)
  have hrat (u : ℂ) : ((1 + u) / (1 - u)).re =
      (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
    rw [Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hid (x : ℝ) :
      ‖(1 - e (2 * Real.pi * x) * z)⁻¹‖ ^ 2 =
        (g (e (2 * Real.pi * x))).re / (1 - ‖z‖ ^ 2) := by
    change _ = ((1 + e (2 * Real.pi * x) * z) / (1 - e (2 * Real.pi * x) * z)).re / (1 - ‖z‖ ^ 2)
    rw [hrat, norm_mul, EulerTail.norm_e, one_mul, norm_inv, inv_pow, div_right_comm,
      div_self hpos.ne', one_div]
  simp_rw [hid]
  rw [integral_div, integral_phase_re hg]
  simp [g, one_div]

lemma integral_prime_prod (A : Finset ℕ) (hA : A ⊆ Nat.primesLE K)
    (f : ℕ → ℂ → ℝ) :
    (∫ x, ∏ p ∈ A, f p (mult K x p) ∂μ K) =
      ∏ p ∈ A, ∫ t in Set.Icc (0 : ℝ) 1, f p (e (2 * Real.pi * t)) := by
  let g (i : Fin (K+1)) (t : ℝ) : ℝ :=
    if i.val ∈ A then f i.val (e (2 * Real.pi * t)) else 1
  have hre (F : ℕ → ℝ) :
      (∏ i : Fin (K+1), if i.val ∈ A then F i.val else 1) = ∏ p ∈ A, F p := by
    have hsub : A ⊆ range (K+1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hA hp)).1)
    rw [Fin.prod_univ_eq_prod_range (fun p => if p ∈ A then F p else 1),
      Finset.prod_ite_mem, inter_eq_right.mpr hsub]
  have hex (x : X K) : (∏ p ∈ A, f p (mult K x p)) = ∏ i, g i (x i) := by
    let F : ℕ → ℝ := fun p => f p (e (2 * Real.pi * x (Fin.ofNat (K+1) p)))
    calc
      _ = ∏ p ∈ A, F p := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨hpk, hpr⟩ := Nat.mem_primesLE.mp (hA hp)
        rw [mult_at_prime x hpr hpk]
      _ = _ := by
        rw [← hre F]
        apply prod_congr rfl
        intro i _
        have he : Fin.ofNat (K+1) i.val = i := Fin.ext
          ((Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt i.isLt))
        simp only [g, F, he]
  simp_rw [hex]
  rw [mult_mu_pi, integral_fintype_prod_eq_prod (E := fun _ => ℝ) g,
    ← hre (fun p => ∫ t in Set.Icc (0 : ℝ) 1, f p (e (2 * Real.pi * t)))]
  apply prod_congr rfl
  intro i _
  by_cases hi : i.val ∈ A
  · simp [g, hi]
  · simp [g, hi, Measure.real, Real.volume_Icc]


lemma integral_prime_geom_sq (A : Finset ℕ) (hA : A ⊆ Nat.primesLE K)
    (z : ℕ → ℂ) (hz : ∀ p ∈ A, ‖z p‖ < 1) :
    (∫ x, ‖∏ p ∈ A, (1 - mult K x p * z p)⁻¹‖ ^ 2 ∂μ K) =
      ∏ p ∈ A, (1 - ‖z p‖ ^ 2)⁻¹ := by
  simp only [Complex.norm_prod, ← Finset.prod_pow]
  refine (integral_prime_prod A hA (fun p w => ‖(1 - w * z p)⁻¹‖ ^ 2)).trans ?_
  exact prod_congr rfl fun p hp => integral_phase_geom_sq (hz p hp)

lemma integral_prime_denom_sq (A : Finset ℕ) (hA : A ⊆ Nat.primesLE K)
    (z : ℕ → ℂ) :
    (∫ x, ‖∏ p ∈ A, (1 - mult K x p * z p)‖ ^ 2 ∂μ K) =
      ∏ p ∈ A, (1 + ‖z p‖ ^ 2) := by
  simp only [Complex.norm_prod, ← Finset.prod_pow]
  refine (integral_prime_prod A hA (fun p w => ‖1 - w * z p‖ ^ 2)).trans ?_
  exact prod_congr rfl fun p _ => integral_phase_denom_sq (z p)

lemma geom_euler_bound {H : ℝ} (hH : 0 < H) (A : Finset ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, (1 - (p : ℝ) ^ (-1 - 1 / H : ℝ))⁻¹) ≤ 1 + H := by
  let r : ℝ := -1 - 1 / H
  have hr : r < -1 := sub_lt_self _ (by positivity)
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ r
      map_one' := by simp
      map_mul' := by
        intro m n
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
  have hs : Summable f := Real.summable_nat_rpow.mpr hr
  have heq := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs A
  rw [filter_true_of_mem hp] at heq
  change (∏ p ∈ A, (1 - f p)⁻¹) ≤ 1 + H
  rw [heq]
  refine le_trans (hs.tsum_subtype_le _ _ ?_) (euler_tsum_le hH)
  exact fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma geom_fac_prod_bound (hK : 2 ≤ K) (hs : 1 ≤ s.re) (A : Finset ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, (1 - ‖fac K p s‖ ^ 2)⁻¹) ≤ 1 + h K / (2 * s.re) := by
  have hh := geom_h_pos hK
  have hs0 : 0 < s.re := by linarith
  refine le_of_eq_of_le ?_ (geom_euler_bound (H := h K / (2 * s.re)) (by positivity) A hp)
  apply prod_congr rfl
  intro p hpa
  rw [fac_norm_sq hK (hp p hpa), one_div, inv_div]

lemma geom_denom_prod_bound (hK : 2 ≤ K) (hs : 1 ≤ s.re) (A : Finset ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, (1 + ‖fac K p s‖ ^ 2)) ≤ 1 + h K / (2 * s.re) := by
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_)
    (geom_fac_prod_bound hK hs A hp)
  intro p hpa
  have hlt := fac_norm_lt_one hK (hp p hpa) hs
  have hpos : 0 < 1 - ‖fac K p s‖ ^ 2 := by nlinarith [norm_nonneg (fac K p s)]
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith [sq_nonneg (‖fac K p s‖ ^ 2)]

lemma integral_prime_fac_geom_sq_le (hK : 2 ≤ K) (hs : 1 ≤ s.re)
    (A : Finset ℕ) (hA : A ⊆ Nat.primesLE K) :
    (∫ x, ‖∏ p ∈ A, (1 - mult K x p * fac K p s)⁻¹‖ ^ 2 ∂μ K) ≤
      1 + h K / (2 * s.re) := by
  rw [integral_prime_geom_sq A hA (fun p => fac K p s)
    (fun _ hp => fac_norm_lt_one hK (Nat.prime_of_mem_primesLE (hA hp)) hs)]
  exact geom_fac_prod_bound hK hs A (fun _ hp => Nat.prime_of_mem_primesLE (hA hp))

lemma integral_prime_fac_denom_sq_le (hK : 2 ≤ K) (hs : 1 ≤ s.re)
    (A : Finset ℕ) (hA : A ⊆ Nat.primesLE K) :
    (∫ x, ‖∏ p ∈ A, (1 - mult K x p * fac K p s)‖ ^ 2 ∂μ K) ≤
      1 + h K / (2 * s.re) := by
  rw [integral_prime_denom_sq A hA (fun p => fac K p s)]
  exact geom_denom_prod_bound hK hs A (fun _ hp => Nat.prime_of_mem_primesLE (hA hp))

lemma integral_prodL_norm_sq_le' (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    (∫ x, ‖prodL K x s‖ ^ 2 ∂μ K) ≤ 1 + h K / (2 * s.re) :=
  integral_prime_fac_geom_sq_le hK hs _ (Subset.refl _)

lemma integral_prodL_inv_norm_sq_le' (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    (∫ x, ‖(prodL K x s)⁻¹‖ ^ 2 ∂μ K) ≤ 1 + h K / (2 * s.re) := by
  simp only [prodL, Finset.prod_inv_distrib, inv_inv]
  exact integral_prime_fac_denom_sq_le hK hs _ (Subset.refl _)

lemma geom_bound_le (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    1 + h K / (2 * s.re) ≤ 2 * h K := by
  have hlog : (2:ℝ) / 3 ≤ h K :=
    le_trans (by linarith [Real.log_two_gt_d9] : (2:ℝ) / 3 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
  have hd : h K / (2 * s.re) ≤ h K / 2 :=
    div_le_div_of_nonneg_left (geom_h_pos hK).le (by norm_num) (by linarith)
  linarith

theorem integral_prodL_norm_sq_le (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    (∫ x, ‖prodL K x s‖ ^ 2 ∂μ K) ≤ 2 * h K :=
  (integral_prodL_norm_sq_le' hK hs).trans (geom_bound_le hK hs)

theorem integral_prodL_inv_norm_sq_le (hK : 2 ≤ K) (hs : 1 ≤ s.re) :
    (∫ x, ‖(prodL K x s)⁻¹‖ ^ 2 ∂μ K) ≤ 2 * h K :=
  (integral_prodL_inv_norm_sq_le' hK hs).trans (geom_bound_le hK hs)

theorem integral_D_inv_norm_sq_le (hK : 2 ≤ K) :
    (∫ x, ‖(D K x)⁻¹‖ ^ 2 ∂μ K) ≤ 2 * h K :=
  integral_prodL_inv_norm_sq_le hK (by simp)

theorem integral_D_norm_inv_sq_le (hK : 2 ≤ K) :
    (∫ x, (‖D K x‖ ^ 2)⁻¹ ∂μ K) ≤ 2 * h K := by
  simpa only [norm_inv, inv_pow] using integral_D_inv_norm_sq_le hK

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform
namespace SM4

def mellinLine (τ : ℝ) : ℂ := 1 + Complex.I * τ

def fCut (z : ℂ) (x : ℝ) : ℂ :=
  if x ≤ 1 then Complex.exp (Complex.I * z * (1 - x)) - 1 else 0

def gCut (s : ℂ) (x : ℝ) : ℂ :=
  -Complex.exp (-s * (max (1 / 4 : ℝ) x : ℝ))

def fKernel (z : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (mellinLine τ) * (1 / (mellinLine τ - Complex.I * z) - 1 / mellinLine τ)

def gKernel (s : ℂ) (τ : ℝ) : ℂ :=
  -Complex.exp ((mellinLine τ - s) / 4) * (1 / mellinLine τ + 1 / (s - mellinLine τ))

lemma mellinLine_re (τ : ℝ) : (mellinLine τ).re = 1 := by simp [mellinLine]
lemma mellinLine_norm (τ : ℝ) : 1 ≤ ‖mellinLine τ‖ := by
  simpa only [mellinLine_re] using Complex.re_le_norm (mellinLine τ)
lemma mellinLine_ne (τ : ℝ) : mellinLine τ ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (mellinLine_norm τ))
lemma mellinLine_sq (τ : ℝ) : ‖mellinLine τ‖ ^ 2 = 1 + τ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [mellinLine, sq]

lemma continuous_fCut (z : ℂ) : Continuous (fCut z) := by
  unfold fCut
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx
  change x = 1 at hx
  simp [hx]

lemma continuous_gCut (s : ℂ) : Continuous (gCut s) := by
  unfold gCut
  fun_prop

private lemma splitIntegral {h l r : ℝ → ℂ} {b : ℝ}
    (hl : IntegrableOn l (Set.Iic b)) (hr : IntegrableOn r (Set.Ioi b))
    (el : Set.EqOn h l (Set.Iic b)) (er : Set.EqOn h r (Set.Ioi b)) :
    Integrable h ∧ (∫ x, h x) = (∫ x in Set.Iic b, l x) + ∫ x in Set.Ioi b, r x := by
  have hi : Integrable h := by
    have hu := (hl.congr_fun el.symm measurableSet_Iic).union
      (hr.congr_fun er.symm measurableSet_Ioi)
    simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hu
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hi, Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic el, setIntegral_congr_fun measurableSet_Ioi er]

private lemma fExponent {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (τ : ℝ) :
    0 < (mellinLine τ - Complex.I * z).re := by
  rw [Complex.sub_re, mellinLine_re]
  have h := Complex.re_le_norm (Complex.I * z)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  linarith

private lemma gExponent {s : ℂ} (hs : 2 ≤ s.re) (τ : ℝ) :
    (mellinLine τ - s).re < 0 := by
  rw [Complex.sub_re, mellinLine_re]
  linarith

lemma fCut_transform {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (τ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (mellinLine τ * x) * fCut z x) ∧
    (∫ x : ℝ, Complex.exp (mellinLine τ * x) * fCut z x) = fKernel z τ := by
  have h₁ := fExponent hz τ
  have h₂ : 0 < (mellinLine τ).re := by rw [mellinLine_re]; norm_num
  have hl := (integrableOn_exp_mul_complex_Iic h₁ 1).const_mul (Complex.exp (Complex.I * z))
  have hm := integrableOn_exp_mul_complex_Iic h₂ 1
  have hr : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioi (1 : ℝ)) := integrable_zero _ _ _
  have he := splitIntegral (h := fun x : ℝ => Complex.exp (mellinLine τ * x) * fCut z x)
    (hl.sub hm) hr (by
      intro x hx
      change x ≤ 1 at hx
      simp only [fCut, ite_eq_left hx, Pi.sub_apply, mul_sub, mul_one, ← Complex.exp_add]
      ring_nf) (by
      intro x hx
      change 1 < x at hx
      simp [fCut, ite_eq_right (not_le.mpr hx)])
  refine ⟨he.1, he.2.trans ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hl hm, integral_const_mul, integral_exp_mul_complex_Iic h₁,
    integral_exp_mul_complex_Iic h₂, integral_zero, add_zero, Complex.ofReal_one, mul_one,
    mul_one, ← mul_div_assoc, ← Complex.exp_add, show Complex.I * z + (mellinLine τ - Complex.I * z) = mellinLine τ by ring, fKernel]
  ring

lemma gCut_transform {s : ℂ} (hs : 2 ≤ s.re) (τ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (mellinLine τ * x) * gCut s x) ∧
    (∫ x : ℝ, Complex.exp (mellinLine τ * x) * gCut s x) = gKernel s τ := by
  have h₁ : 0 < (mellinLine τ).re := by rw [mellinLine_re]; norm_num
  have h₂ := gExponent hs τ
  have hl := (integrableOn_exp_mul_complex_Iic h₁ (1 / 4)).const_mul (-Complex.exp (-s / 4))
  have hr := (integrableOn_exp_mul_complex_Ioi h₂ (1 / 4)).neg
  have he := splitIntegral (h := fun x : ℝ => Complex.exp (mellinLine τ * x) * gCut s x)
    hl hr (by
      intro x hx
      change x ≤ 1 / 4 at hx
      simp only [gCut, max_eq_left hx, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring_nf) (by
      intro x hx
      change 1 / 4 < x at hx
      simp only [gCut, max_eq_right hx.le, mul_neg, ← Complex.exp_add, Pi.neg_apply]
      ring_nf)
  refine ⟨he.1, he.2.trans ?_⟩
  simp only [Pi.neg_apply]
  rw [integral_const_mul, integral_exp_mul_complex_Iic h₁, integral_neg,
    integral_exp_mul_complex_Ioi h₂, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, neg_mul, ← mul_div_assoc, ← Complex.exp_add,
    show -s / 4 + mellinLine τ * (1 / 4) = (mellinLine τ - s) / 4 by ring,
    show (mellinLine τ - s) * (1 / 4) = (mellinLine τ - s) / 4 by ring,
    gKernel, ← neg_sub (mellinLine τ) s, div_neg]
  ring


/-- The sign and scale agree with the convention λ = 1 + iτ. -/
lemma mellinLine_inversion {h K : ℝ → ℂ} (hc : Continuous h)
    (ht : ∀ τ : ℝ, Integrable (fun x : ℝ => Complex.exp (mellinLine τ * x) * h x) ∧
      (∫ x : ℝ, Complex.exp (mellinLine τ * x) * h x) = K τ)
    (hk : Integrable K) (x : ℝ) :
    h x = 1 / (2 * (Real.pi : ℂ)) *
      ∫ τ : ℝ, Complex.exp (-mellinLine τ * x) * K τ := by
  let W : ℝ → ℂ := fun y => Complex.exp y * h y
  let c : ℝ := -2 * Real.pi
  have hW : Integrable W := by
    simpa [mellinLine, W] using (ht 0).1
  have hcont : Continuous W := by unfold W; fun_prop
  have transform : 𝓕 W = fun w : ℝ => K (c * w) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul, ← (ht (c * w)).2]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul, W, ← mul_assoc, ← Complex.exp_add, mellinLine, c,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring_nf
  have hF : Integrable (𝓕 W) := by
    rw [transform]
    exact hk.comp_mul_left' (by unfold c; exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have he := hW.fourierInv_fourier_eq hF (hcont.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, transform] at he
  let G : ℝ → ℂ := fun τ => Complex.exp (-mellinLine τ * x) * K τ
  calc
    h x = Complex.exp (-(x : ℂ)) * W x := by
      rw [show W x = Complex.exp x * h x from rfl, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = ∫ w : ℝ, G (c * w) := by
      rw [← he, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      simp only [G, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mellinLine, c,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring_nf
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_inv, show |c| = 2 * Real.pi by
        rw [show c = -(2 * Real.pi) by unfold c; ring, abs_neg, abs_of_pos (by positivity)],
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]

lemma mellinLine_integrable {K : ℝ → ℂ} (hk : Integrable K) (x : ℝ) :
    Integrable (fun τ : ℝ => Complex.exp (-mellinLine τ * x) * K τ) := by
  have hm : Continuous (fun τ : ℝ => Complex.exp (-mellinLine τ * x)) := by
    unfold mellinLine
    fun_prop
  refine (hk.norm.const_mul (Real.exp (-x))).mono'
    (hm.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
  filter_upwards with τ
  simp [Complex.norm_exp, Complex.mul_re, mellinLine_re]


private lemma fKernel_ne {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (τ : ℝ) :
    mellinLine τ - Complex.I * z ≠ 0 := by
  exact norm_pos_iff.mp ((fExponent hz τ).trans_le (Complex.re_le_norm _))

private lemma gKernel_lower {s : ℂ} (hs : 2 ≤ s.re) (τ : ℝ) :
    1 ≤ ‖s - mellinLine τ‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re, mellinLine_re]
  linarith

private lemma gKernel_ne {s : ℂ} (hs : 2 ≤ s.re) (τ : ℝ) :
    s - mellinLine τ ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (gKernel_lower hs τ))

lemma continuous_mellinLine : Continuous mellinLine := by
  unfold mellinLine
  fun_prop

lemma continuous_fKernel {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : Continuous (fKernel z) := by
  have h := continuous_mellinLine
  have h₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have h₂ : Continuous (fun _ : ℝ => Complex.I * z) := continuous_const
  have h₃ := h₁.div (h.sub h₂) (fKernel_ne hz)
  have h₄ := h₁.div h mellinLine_ne
  exact h.cexp.mul (h₃.sub h₄)

lemma continuous_gKernel {s : ℂ} (hs : 2 ≤ s.re) : Continuous (gKernel s) := by
  have h := continuous_mellinLine
  have h₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have h₂ : Continuous (fun _ : ℝ => s) := continuous_const
  have h₃ := h₁.div (h₂.sub h) (gKernel_ne hs)
  have h₄ := h₁.div h mellinLine_ne
  have h₅ : Continuous (fun τ => -Complex.exp ((mellinLine τ - s) / 4)) := by fun_prop
  exact h₅.mul (h₄.add h₃)

lemma norm_fKernel_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (τ : ℝ) :
    ‖fKernel z τ‖ ≤ Real.exp 1 / (1 + τ ^ 2) := by
  have h₀ := mellinLine_ne τ
  have h₁ := fKernel_ne hz τ
  have ht := norm_sub_norm_le (mellinLine τ) (Complex.I * z)
  rw [norm_mul, Complex.norm_I, one_mul] at ht
  have hb : ‖z‖ * ‖mellinLine τ‖ ≤ ‖mellinLine τ - Complex.I * z‖ := by
    nlinarith [mellinLine_norm τ, mul_le_mul_of_nonneg_right hz (norm_nonneg (mellinLine τ))]
  have he : 1 / (mellinLine τ - Complex.I * z) - 1 / mellinLine τ =
      Complex.I * z / ((mellinLine τ - Complex.I * z) * mellinLine τ) := by
    field_simp
    ring
  rw [fKernel, he, norm_mul, Complex.norm_exp, mellinLine_re, norm_div, norm_mul,
    Complex.norm_I, one_mul, norm_mul, ← mellinLine_sq, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₀))
    (pow_pos (norm_pos_iff.mpr h₀) 2)).2
  calc
    _ = Real.exp 1 * ((‖z‖ * ‖mellinLine τ‖) * ‖mellinLine τ‖) := by ring
    _ ≤ _ := by gcongr

lemma norm_gKernel_le {s : ℂ} (hs : 2 ≤ s.re) (τ : ℝ) :
    ‖gKernel s τ‖ ≤ Real.exp ((1 - s.re) / 4) * (1 + ‖s‖) ^ 2 / (1 + τ ^ 2) := by
  have h₀ := mellinLine_ne τ
  have h₁ := gKernel_ne hs τ
  have ht := norm_sub_norm_le (mellinLine τ) s
  rw [norm_sub_rev] at ht
  have hb : ‖mellinLine τ‖ ≤ (1 + ‖s‖) * ‖s - mellinLine τ‖ := by
    nlinarith [mul_le_mul_of_nonneg_left (gKernel_lower hs τ) (norm_nonneg s)]
  have he : 1 / mellinLine τ + 1 / (s - mellinLine τ) =
      s / ((s - mellinLine τ) * mellinLine τ) := by
    field_simp
    ring
  have hre : ((mellinLine τ - s) / 4).re = (1 - s.re) / 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
      Complex.sub_re, mellinLine_re]
  rw [gKernel, he, norm_mul, norm_neg, Complex.norm_exp, hre, norm_div, norm_mul,
    ← mellinLine_sq, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₀))
    (pow_pos (norm_pos_iff.mpr h₀) 2)).2
  calc
    _ = Real.exp ((1 - s.re) / 4) * ‖s‖ * ‖mellinLine τ‖ * ‖mellinLine τ‖ := by ring
    _ ≤ Real.exp ((1 - s.re) / 4) * (1 + ‖s‖) * ((1 + ‖s‖) * ‖s - mellinLine τ‖) *
        ‖mellinLine τ‖ := by gcongr; linarith
    _ = _ := by ring

lemma integrable_fKernel {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : Integrable (fKernel z) := by
  refine (integrable_inv_one_add_sq.const_mul (Real.exp 1)).mono'
    (continuous_fKernel hz).aestronglyMeasurable ?_
  filter_upwards with τ
  simpa only [div_eq_mul_inv] using norm_fKernel_le hz τ

lemma integrable_gKernel {s : ℂ} (hs : 2 ≤ s.re) : Integrable (gKernel s) := by
  refine (integrable_inv_one_add_sq.const_mul (Real.exp ((1 - s.re) / 4) * (1 + ‖s‖) ^ 2)).mono'
    (continuous_gKernel hs).aestronglyMeasurable ?_
  filter_upwards with τ
  simpa only [div_eq_mul_inv] using norm_gKernel_le hs τ

theorem fCut_inversion {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (x : ℝ) :
    fCut z x = 1 / (2 * (Real.pi : ℂ)) *
      ∫ τ : ℝ, Complex.exp (-mellinLine τ * x) * fKernel z τ :=
  mellinLine_inversion (continuous_fCut z) (fCut_transform hz) (integrable_fKernel hz) x

theorem gCut_inversion {s : ℂ} (hs : 2 ≤ s.re) (x : ℝ) :
    gCut s x = 1 / (2 * (Real.pi : ℂ)) *
      ∫ τ : ℝ, Complex.exp (-mellinLine τ * x) * gKernel s τ :=
  mellinLine_inversion (continuous_gCut s) (gCut_transform hs) (integrable_gKernel hs) x

end SM4
end
end
