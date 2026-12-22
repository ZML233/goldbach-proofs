import Conjectures.TriangleLogSaving.Bz03.Reduction
import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionShiftedMangoldtMean
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaTranslatedPartialFractions
import Conjectures.TriangleLogSaving.N04cV2.Sec012
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaDigammaRealPart
import Conjectures.TriangleLogSaving.N04cV2.Sec3

/-
Notes on BZ03.
The triangle reduction is adapted from our N05c work, using the verified
N05dV2 band. We average core radii, then use a second logarithmic difference
of the shifted Mangoldt formula. A sum over short zero intervals gives
the constant for the center. For the half band we estimate the oscillatory
endpoint separately. The final block uses the next zero to bound log B.
-/

/-! The second log difference has a tent weight on the integers.
On the zero side we keep the better of two pointwise bounds. -/
namespace BZ03
noncomputable section
open Real Finset
open Complex (I)

def tent (w t : ℝ) : ℝ := max (1 - |t|/w) 0

lemma tent_le {w : ℝ} (hw : 0 < w) (t : ℝ) :
    0 ≤ tent w t ∧ tent w t ≤ 1 := by
  unfold tent
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) zero_le_one⟩

lemma tent_eq_zero {w t : ℝ} (hw : 0 < w) (ht : w ≤ |t|) : tent w t = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr ht))

lemma tent_diff {w : ℝ} (hw : 0 < w) (u v : ℝ) :
    (max (u+w-v) 0 - max (u-v) 0)/w -
      (max (u-v) 0 - max (u-w-v) 0)/w = tent w (v-u) := by
  unfold tent
  rcases le_total v (u-w) with h|h
  · rw [abs_of_nonpos (by linarith : v-u ≤ 0),
      max_eq_left (by linarith : 0 ≤ u+w-v), max_eq_left (by linarith : 0 ≤ u-v),
      max_eq_left (by linarith : 0 ≤ u-w-v),
      max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr (by linarith)))]
    ring
  rw [max_eq_right (by linarith : u-w-v ≤ 0)]
  rcases le_total v u with h'|h'
  · rw [abs_of_nonpos (by linarith : v-u ≤ 0), max_eq_left (by linarith : 0 ≤ u+w-v),
      max_eq_left (by linarith : 0 ≤ u-v),
      max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr (by linarith)))]
    field_simp
    ring
  rw [abs_of_nonneg (by linarith : 0 ≤ v-u), max_eq_right (by linarith : u-v ≤ 0)]
  rcases le_total v (u+w) with h''|h''
  · rw [max_eq_left (by linarith : 0 ≤ u+w-v),
      max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr (by linarith)))]
    field_simp
    ring
  rw [max_eq_right (by linarith : u+w-v ≤ 0),
      max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr (by linarith)))]
  ring

def kernel (u w : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*((u-w : ℝ):ℂ)) * (Complex.exp (s*w)-1)^2 / ((w:ℂ)*s^2)

lemma exp_step {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z-1‖ ≤ ‖z‖ := by
  have h := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hu)
    (show (0:ℂ).re ≤ 0 by simp) hz
  simpa using h

lemma kernel_bounds (u : ℝ) {w : ℝ} (hw : 0 < w) {s : ℂ} (hs : s.re ≤ 0)
    (hne : s ≠ 0) :
    ‖kernel u w s‖ ≤ Real.exp (s.re * (u-w)) * w ∧
    ‖kernel u w s‖ * (w*‖s‖^2) ≤ 4 * Real.exp (s.re * (u-w)) := by
  have h₀ : (s*(w:ℂ)).re ≤ 0 := by simpa using mul_nonpos_of_nonpos_of_nonneg hs hw.le
  have h₁ := exp_step h₀
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw] at h₁
  have h₂ : ‖Complex.exp (s*w)-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    linarith [Real.exp_le_one_iff.mpr h₀]
  have hd : 0 < w*‖s‖^2 := by have := norm_pos_iff.mpr hne; positivity
  rw [kernel,norm_div,norm_mul,norm_pow,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hw,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  constructor
  · rw [div_le_iff₀ hd]
    calc
      _ ≤ Real.exp (s.re*(u-w)) * (‖s‖*w)^2 := by gcongr
      _ = _ := by ring
  · rw [div_mul_cancel₀ _ hd.ne',mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (Complex.exp (s*w)-1)])
      (Real.exp_pos _).le

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory

set_option maxHeartbeats 1200000 in
private lemma integrated_step {a b : ℝ} (h : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => if a ≤ x then 2/x^3 else (0:ℝ)) volume 1 b ∧
    (∫ x in (1:ℝ)..b, if a ≤ x then 2/x^3 else (0:ℝ)) = 1/a^2 - 1/b^2 := by
  have h₀ : IntervalIntegrable (fun x => if a ≤ x then 2/x^3 else (0:ℝ)) volume 1 a := by
    refine (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le h] at hx
    simp [hx.2.not_ge]
  have hc : ContinuousOn (fun x : ℝ => 2/x^3) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 3) fun x hx =>
      pow_ne_zero 3 (show x ≠ 0 by linarith [hx.1])
  have h₁ : IntervalIntegrable (fun x => if a ≤ x then 2/x^3 else (0:ℝ)) volume a b := by
    refine hc.intervalIntegrable.congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le hab] at hx
    simp [hx.1.le]
  have he : (∫ x in (1:ℝ)..a, if a ≤ x then 2/x^3 else (0:ℝ)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1) (b := a) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    have hn : ∀ᵐ x ∂volume, x ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hn] with x hn' hx
    rw [Set.uIoc_of_le h] at hx
    simp [(lt_of_le_of_ne hx.2 hn').not_ge]
  refine ⟨h₀.trans h₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, he, zero_add]
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(1/t^2)) (2/x^3) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx' : x ≠ 0 := by linarith [hx.1]
    have hu := ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).pow 2)
      (pow_ne_zero 2 hx')).neg
    refine hu.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    <;> ring
  refine (intervalIntegral.integral_congr (g := fun x : ℝ => 2/x^3) ?_).trans
    ((intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).trans (by ring))
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  simp [hx.1]

/- A finite counting estimate with a logarithmic error yields a sharp reciprocal-square bound. -/
set_option maxHeartbeats 1200000 in
lemma layer {s : Finset ℕ} (d : ℕ → ℝ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h1 : ∀ i ∈ s, 1 ≤ d i)
    (count : ∀ x : ℝ, 1 ≤ x →
      ((s.filter fun i => d i ≤ x).card : ℝ) ≤ x * (C+D*log x)) :
    ∑ i ∈ s, 1/(d i)^2 ≤ 2*(C+D) := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  let b := s.sup' h d
  have hb (i : ℕ) (hi : i ∈ s) : d i ≤ b := le_sup' d hi
  obtain ⟨i,hi⟩ := h
  have h1b := (h1 i hi).trans (hb i hi)
  have hb0 : 0 < b := by linarith
  let f (i : ℕ) (x : ℝ) := if d i ≤ x then 2/x^3 else 0
  let g (x : ℝ) := 2*(C+D*log x)/x^2
  have hfi (i : ℕ) (hi : i ∈ s) : IntervalIntegrable (f i) volume 1 b :=
    (integrated_step (h1 i hi) (hb i hi)).1
  have hg : ContinuousOn g (Set.uIcc 1 b) := by
    rw [Set.uIcc_of_le h1b]
    have hlog := (continuousOn_id (s := Set.Icc 1 b)).log (fun x hx => by
      change x ≠ 0; linarith [hx.1])
    exact (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hlog))).div
      (by fun_prop) (fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
  have hgd : ∀ x ∈ Set.uIcc 1 b,
      HasDerivAt (fun t : ℝ => -(2*(C+D+D*log t)/t)) (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le h1b] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    refine ((((((Real.hasDerivAt_log hx0).const_mul D).const_add (C+D)).const_mul 2).div
      (hasDerivAt_id' x) hx0).neg).congr_deriv ?_
    unfold g
    field_simp
    <;> ring
  have hi' : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 1 b :=
    by simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hfi
  have hle : (∫ x in (1:ℝ)..b, ∑ i ∈ s, f i x) ≤ ∫ x in (1:ℝ)..b, g x := by
    refine intervalIntegral.integral_mono_on h1b hi' hg.intervalIntegrable ?_
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    unfold f g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (count x hx.1) (by positivity : 0 ≤ 2/x^3)).trans_eq ?_
    field_simp
    <;> ring
  rw [intervalIntegral.integral_finsetSum hfi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hg.intervalIntegrable] at hle
  rw [sum_congr rfl (fun i hi => (integrated_step (h1 i hi) (hb i hi)).2),
    sum_sub_distrib,sum_const,nsmul_eq_mul,Real.log_one] at hle
  have hlast := count b h1b
  rw [filter_true_of_mem (fun i hi => hb i hi)] at hlast
  have hrest : (s.card:ℝ) * (1/b^2) ≤ (C+D*log b)/b := by
    refine (mul_le_mul_of_nonneg_right hlast (by positivity : 0 ≤ 1/b^2)).trans_eq ?_
    field_simp
  have hlb := log_nonneg h1b
  have hg0 : 0 ≤ (C+D*log b)/b := by positivity
  have hd0 : 0 ≤ D/b := by positivity
  simp only [div_eq_mul_inv,inv_one] at hle hrest hg0 hd0 ⊢
  linarith only [hle,hrest,hg0,hd0]

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt

private lemma weighted_expand (a : ℕ → ℂ) (u : ℝ) (N : ℕ) (h : exp u ≤ N) :
    logWeightedSum a (exp u) =
       ∑ n ∈ Icc 1 N, a n * ((max (u-log n) 0 : ℝ):ℂ) := by
  have hiff (n : ℕ) (hn : 1 ≤ n) : n ≤ ⌊exp u⌋₊ ↔ log n ≤ u := by
    rw [Nat.le_floor_iff (exp_pos _).le,Real.log_le_iff_le_exp (by positivity)]
  let S := Icc 1 ⌊exp u⌋₊
  have hsub : S ⊆ Icc 1 N :=
    Icc_subset_Icc_right (Nat.floor_le_of_le h)
  unfold logWeightedSum
  refine (sum_congr (s₂ := S) rfl (g := fun n => a n * ((max (u-log n) 0 : ℝ):ℂ)) ?_).trans
    (sum_subset hsub ?_)
  · intro n hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    rw [Real.log_div (exp_pos _).ne' (by positivity),log_exp,max_eq_left
      (sub_nonneg.mpr ((hiff n hn₀).mp hn₁))]
  · intro n hn hn'
    have hp := (mem_Icc.mp hn).1
    have h₀ : ¬ log n ≤ u := fun e => hn' (mem_Icc.mpr ⟨hp,(hiff n hp).mpr e⟩)
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h₀)),Complex.ofReal_zero,mul_zero]

lemma double_diff (a : ℕ → ℂ) (u w : ℝ) (hw : 0 < w) (N : ℕ) (hN : exp (u+w) ≤ N) :
    (logWeightedSum a (exp (u+w)) - logWeightedSum a (exp u))/(w:ℂ) -
    (logWeightedSum a (exp u) - logWeightedSum a (exp (u-w)))/(w:ℂ) =
      ∑ n ∈ Icc 1 N, a n * ((tent w (log n-u)):ℂ) := by
  have hu := (Real.exp_le_exp.mpr (by linarith : u ≤ u+w)).trans hN
  have hm := (Real.exp_le_exp.mpr (by linarith : u-w ≤ u)).trans hu
  rw [weighted_expand a _ N hN,weighted_expand a _ N hu,weighted_expand a _ N hm,
    ← sum_sub_distrib,← sum_sub_distrib,Finset.sum_div,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← tent_diff hw u (log n)]
  push_cast
  ring

lemma kernel_diff (u w : ℝ) (s : ℂ) :
    logarithmicPoleSlope s u w - logarithmicPoleSlope s (u-w) w = kernel u w s := by
  have he : Complex.exp (s * u) = Complex.exp (s*((u-w:ℝ):ℂ)) * Complex.exp (s*w) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [logarithmicPoleSlope,logarithmicPoleSlope,kernel,he]
  ring

lemma kernel_series (u w : ℝ) (hu : w ≤ u) (hw : 0 < w) {g : ℕ → ℂ} {b : ℝ}
    (h : ∀ n, (g n).re ≤ b) (hs : Summable fun n => (‖g n‖^2)⁻¹) :
    HasSum (fun n => kernel u w (g n))
      ((∑' n, logarithmicPoleSlope (g n) u w) -
        ∑' n, logarithmicPoleSlope (g n) (u-w) w) := by
  have h₁ := hasSum_logarithmicPoleSlope h hs (u:=u) (h:=w)
    (by linarith) (by linarith)
  have h₂ := hasSum_logarithmicPoleSlope h hs (u:=u-w) (h:=w)
    (by linarith) (by linarith)
  exact (h₁.summable.hasSum.sub h₂.summable.hasSum).congr_fun fun n => (kernel_diff u w (g n)).symm

/-- Exact smoothed explicit formula. The linear and logarithmic derivative
terms cancel between the two neighboring slopes. -/
theorem tent_formula (Z : ZetaZeroEnumeration) {s : ℂ} (hs : s ≠ 1)
    (hz : riemannZeta s ≠ 0) {u w : ℝ} (hu : w ≤ u) (hw : 0 < w)
    {N : ℕ} (hN : exp (u+w) ≤ N) :
    (∑ n ∈ Icc 1 N, powMul (-s) (fun j => (Λ j:ℂ)) n * ((tent w (log n-u)):ℂ)) =
      kernel u w (1-s) - (∑' n, kernel u w (Z.zero n-s)) -
        ∑' n, kernel u w (trivialZetaZero n-s) := by
  have h₁ (n : ℕ) : (Z.zero n-s).re ≤ 1-s.re :=
    sub_le_sub_right (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2.le _
  have h₂ (n : ℕ) : (trivialZetaZero n-s).re ≤ 1-s.re := by
    rw [Complex.sub_re]
    apply sub_le_sub_right
    simp [trivialZetaZero,Complex.mul_re]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₃ := shifted_vonMangoldt_slope Z hs hz (u:=u-w) (h:=w)
    (by linarith) (by linarith) hw.ne'
  rw [sub_add_cancel] at h₃
  rw [← double_diff _ _ _ hw _ hN, shifted_vonMangoldt_slope Z hs hz
      (by linarith : 0 ≤ u) (by linarith) hw.ne',h₃,
    (kernel_series u w hu hw h₁ (Z.summable_inv_sq_sub s)).tsum_eq,
    (kernel_series u w hu hw h₂ (summable_trivialZetaZero_inv_sq_sub s)).tsum_eq,
    ← kernel_diff]
  ring

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset TriangleLogSavingN04cV2 AnalyticNumberTheory.RiemannZeta
open scoped Classical

def reflect (Z : ZetaZeroEnumeration) : ZetaZeroEnumeration where
  zero n := star (Z.zero n)
  mem_strip n := star_mem_criticalStripZeros (Z.mem_strip n)
  finite_norm_le R := by simpa using Z.finite_norm_le R
  count_fiber ρ hρ := by
    have he : {n | star (Z.zero n) = ρ} = {n | Z.zero n = star ρ} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => by rw [← h,star_star],fun h => by rw [h,star_star]⟩
    rw [he,Z.count_fiber _ (star_mem_criticalStripZeros hρ),
      analyticOrderNatAt_riemannZeta_star hρ.2.1 hρ.2.2]
  summable_inv_sq := by simpa using Z.summable_inv_sq

set_option maxHeartbeats 850000 in
lemma main_upper {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    znMain b - znMain a ≤ (b-a)*log b/(2*π) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have h₂ := log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 2*π)
  have h₄ : a * (log b - log a) ≤ b-a := by
    rw [← log_div hb0.ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [div_sub_one ha0.ne',le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b - znMain a =
      ((b-a)*(log b-log (2*π)-1) + a*(log b-log a))/(2*π) := by
    rw [znMain,znMain,log_div hb0.ne' (by positivity),log_div ha0.ne' (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h₂])
    (by positivity)

set_option maxHeartbeats 850000 in
lemma side_count (zc : znZ) (Z : ZetaZeroEnumeration) (S : Finset ℕ) {a b T : ℝ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hS : ∀ n ∈ S, a < (Z.zero n).im ∧ (Z.zero n).im ≤ b) :
    (S.card:ℝ) ≤ (b-a)*log T/(2*π)+log T+10 := by
  obtain ⟨U,hu,h₁⟩ := zc a ha
  obtain ⟨V,hv,h₂⟩ := zc b (ha.trans hab)
  have hsub : U ⊆ V := by
    intro z hz
    obtain ⟨h,i,j,k,l⟩ := (hu z).mp hz
    exact (hv z).mpr ⟨h,i,j,k.trans hab,l⟩
  have hm : ∀ n ∈ S, Z.zero n ∈ V \ U := by
    intro n hn
    obtain ⟨hz,h₃,h₄⟩ := mem_criticalStripZeros.mp (Z.mem_strip n)
    obtain ⟨h₅,h₆⟩ := hS n hn
    rw [mem_sdiff,hv,hu]
    exact ⟨⟨h₃,h₄,by linarith,h₆,hz⟩,fun h => h₅.not_ge h.2.2.2.1⟩
  let f (w : ℂ) := analyticOrderNatAt riemannZeta w
  have hnat : S.card ≤ ∑ z ∈ V \ U, f z := by
    have hsum := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hsum
    rw [← hsum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨a₀,b₀,_,_,c₀⟩ := (hv z).mp (mem_sdiff.mp hz).1
    have hf : {n | Z.zero n = z}.Finite := (Z.finite_norm_le ‖z‖).subset fun n hn =>
      show ‖Z.zero n‖ ≤ ‖z‖ from le_of_eq (congrArg norm hn)
    change _ ≤ analyticOrderNatAt riemannZeta z
    rw [← Z.count_fiber z (mem_criticalStripZeros.mpr ⟨c₀,a₀,b₀⟩),← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => (mem_filter.mp hi).2) hf
  have htot := sum_sdiff (f:=f) hsub
  have hreal : (S.card:ℝ) + ((∑ z ∈ U, f z : ℕ):ℝ) ≤ ((∑ z ∈ V, f z : ℕ):ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hnat _).trans_eq htot
  have hlog₁ := log_le_log (by linarith) (hab.trans hb)
  have hlog₂ := log_le_log (by linarith) hb
  have hlog₃ := log_nonneg (by linarith : 1 ≤ T)
  have hm' := (main_upper ha hab).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hab)) (by positivity))
  unfold f at hreal
  linarith only [hreal,hm',hlog₁,hlog₂,hlog₃,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

def smallMass (Z : ZetaZeroEnumeration) : ℝ := ((Z.finite_norm_le 4).toFinset.card:ℝ) + 20

set_option maxHeartbeats 850000 in
lemma two_sides (zc : znZ) (Z : ZetaZeroEnumeration) (S : Finset ℕ) {r y : ℝ}
    (hr : 3 ≤ r) (hy : 0 ≤ y) (hS : ∀ i ∈ S, |(Z.zero i).im + y| ≤ r) :
    (S.card:ℝ) ≤ (r/π+3)*log (y+r)+smallMass Z := by
  let U := S.filter (fun n => 3 < (Z.zero n).im)
  let V := S.filter (fun n => 3 < -(Z.zero n).im)
  let R := (Z.finite_norm_le 4).toFinset
  have hs : S ⊆ (U ∪ V) ∪ R := by
    intro n hn
    by_cases h₁ : 3 < (Z.zero n).im
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hn,h₁⟩))))
    by_cases h₂ : 3 < -(Z.zero n).im
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hn,h₂⟩))))
    refine mem_union.mpr (.inr ((Z.finite_norm_le 4).mem_toFinset.mpr ?_))
    change ‖Z.zero n‖ ≤ 4
    obtain ⟨_,h₃,h₄⟩ := Z.mem_strip n
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos h₃]
    linarith [abs_le.mpr (show -3 ≤ (Z.zero n).im ∧ (Z.zero n).im ≤ 3 by constructor <;> linarith)]
  have hc : (S.card:ℝ) ≤ U.card + (V.card:ℝ) + R.card := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hp := side_count zc Z U (a:=3) (b:=max 3 (r-y)) (T:=y+r)
    le_rfl (le_max_left _ _) (max_le (by linarith) (by linarith)) (by
      intro n hn
      obtain ⟨hm,h⟩ := mem_filter.mp hn
      exact ⟨h,le_trans (by linarith [(abs_le.mp (hS n hm)).2] : (Z.zero n).im ≤ r-y)
        (le_max_right _ _)⟩)
  have hn := side_count zc (reflect Z) V (a:=max 3 (y-r-1)) (b:=y+r) (T:=y+r)
    (le_max_left _ _) (max_le (by linarith) (by linarith)) le_rfl (by
      intro n hn
      obtain ⟨hm,h⟩ := mem_filter.mp hn
      change max 3 (y-r-1) < -(Z.zero n).im ∧ -(Z.zero n).im ≤ y+r
      obtain ⟨ha,hb⟩ := abs_le.mp (hS n hm)
      exact ⟨max_lt h (by linarith),by linarith⟩)
  have hw : max 3 (r-y)-3 + (y+r-max 3 (y-r-1)) ≤ 2*r+1 := by
    rcases le_total 3 (r-y) with h|h
    · rw [max_eq_right h]; linarith [le_max_left (3:ℝ) (y-r-1)]
    · rw [max_eq_left h]; linarith [le_max_right (3:ℝ) (y-r-1)]
  have hl : 0 ≤ log (y+r) := log_nonneg (by linarith)
  have he : ((max 3 (r-y)-3)*log (y+r)/(2*π)) +
      ((y+r-max 3 (y-r-1))*log (y+r)/(2*π)) ≤ (r/π+1)*log (y+r) := by
    rw [← add_div,← add_mul,div_le_iff₀ (by positivity : 0 < 2*π)]
    refine (mul_le_mul_of_nonneg_right hw hl).trans ?_
    rw [show (r/π+1)*log (y+r)*(2*π) = (2*r+2*π)*log (y+r) by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) hl
  change _ ≤ _ + ((R.card:ℝ)+20)
  linarith only [hp,hn,hc,he]

set_option maxHeartbeats 850000 in
lemma scaled_count (zc : znZ) (Z : ZetaZeroEnumeration) (S : Finset ℕ) {N H y x : ℝ}
    (hN : 0 < N) (hl : 2000 ≤ log N)
    (hh : 1000 ≤ H) (hz : smallMass Z ≤ H) (hh' : H ≤ √N)
    (hy : 0 ≤ y) (hy' : y ≤ √N) (hx : 1 ≤ x)
    (hs : ∀ i ∈ S, |(Z.zero i).im+y| ≤ H*x) :
    (S.card:ℝ) ≤ x*(H*(0.164*log N)+H*log x) := by
  have hH : H ≤ H*x := le_mul_of_one_le_right (by linarith) hx
  have hr : 1000 ≤ H*x := hh.trans hH
  have hlog : log (y+H*x) ≤ log N/2+1+log x := by
    have hbound : y+H*x ≤ 2*√N*x := by nlinarith
    refine (log_le_log (by linarith) hbound).trans ?_
    rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) (by positivity),
      log_sqrt hN.le]
    linarith [log_two_lt_d9]
  have hc : H*x/π+3 ≤ 0.326*(H*x) := by
    have hb : H*x/π ≤ 0.32*(H*x) := by
      rw [div_le_iff₀ pi_pos]
      nlinarith only [mul_nonneg (by linarith : 0 ≤ H*x) (by linarith [pi_gt_d2] : 0 ≤ 0.32*π-1)]
    linarith
  refine (two_sides zc Z S (by linarith : 3 ≤ H*x) hy hs).trans ?_
  have h₁ := mul_le_mul hc hlog (log_nonneg (by linarith)) (by linarith)
  have h₂ := mul_nonneg (by linarith : 0 ≤ H*x) (by linarith : 0 ≤ log N-2000)
  have h₃ := mul_nonneg (by linarith : 0 ≤ H*x) (log_nonneg hx)
  linarith only [h₁,h₂,h₃,hz,hH,hr]

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset Filter TriangleLogSavingN04cV2 AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.DirichletSeries
open scoped ArithmeticFunction.vonMangoldt

def shift (y : ℝ) : ℂ := 1 - (y:ℂ)*Complex.I

set_option maxHeartbeats 1000000 in
@[simp] lemma shift_re (y : ℝ) : (shift y).re = 1 := by simp [shift]
set_option maxHeartbeats 1000000 in
@[simp] lemma shift_im (y : ℝ) : (shift y).im = -y := by simp [shift]

set_option maxHeartbeats 1000000 in
private lemma tsum_bound (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ S : Finset ℕ, ∑ i ∈ S, ‖a i‖ ≤ C) : ‖∑' i, a i‖ ≤ C := by
  by_cases hs : Summable a
  · exact le_of_tendsto hs.hasSum.norm (Eventually.of_forall fun S => (norm_sum_le _ _).trans (h S))
  rw [tsum_eq_zero_of_not_summable hs,norm_zero]
  exact hC

set_option maxHeartbeats 1000000 in
private lemma kernel_control (L y : ℝ) {w H : ℝ} (hw : 0 < w) (hH : H = 2/w)
    (z : ℂ) (hz : z.re = 1/2) :
    ‖kernel L w (z-shift y)‖ ≤ (exp (-(1/2)*(L-w))*w) *
      (1/(max 1 (|z.im+y|/H))^2) := by
  have hr : (z-shift y).re = -(1/2) := by rw [Complex.sub_re,hz,shift_re]; norm_num
  have hn : z-shift y ≠ 0 := fun h => by rw [h,Complex.zero_re] at hr; norm_num at hr
  obtain ⟨ha,hb⟩ := kernel_bounds L hw (by rw [hr]; norm_num : (z-shift y).re ≤ 0) hn
  rw [hr] at ha hb
  have hp : 0 < H := by rw [hH]; positivity
  by_cases he : |z.im+y|/H ≤ 1
  · simpa [max_eq_left he] using ha
  rw [max_eq_right (le_of_not_ge he),← mul_div_assoc,mul_one,
    le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < |z.im+y|/H))]
  have hi : |z.im+y| ≤ ‖z-shift y‖ := by
    simpa only [Complex.sub_im,shift_im,sub_neg_eq_add] using Complex.abs_im_le_norm (z-shift y)
  calc
    _ ≤ ‖kernel L w (z-shift y)‖ * (‖z-shift y‖/H)^2 := by gcongr
    _ = (‖kernel L w (z-shift y)‖ * (w*‖z-shift y‖^2)) * (w/4) := by
      rw [hH]; field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ w/4)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem spectral_bound (zc : znZ) (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N X w y : ℝ} (hN : 0 < N) (hX : 0 < X) (hl : 2000 ≤ log N)
    (hw : 0 < w) (hh : 1000 ≤ 2/w) (hz : smallMass Z ≤ 2/w) (hh' : 2/w ≤ √N)
    (hy : 0 ≤ y) (hy' : y ≤ √N) :
    √X * ‖∑' n, kernel (log X) w (Z.zero n-shift y)‖ ≤ 0.67*log N := by
  let H := 2/w
  let d (n : ℕ) := max 1 (|(Z.zero n).im+y|/H)
  let c := exp (-(1/2)*(log X-w))
  have hh₀ : 0 < H := by unfold H; positivity
  have hc : 0 < c := exp_pos _
  have hp : 0 < log N := by linarith
  have hbound (S : Finset ℕ) : ∑ i ∈ S, ‖kernel (log X) w (Z.zero i-shift y)‖ ≤
      c*w*(2*(H*(0.164*log N)+H)) := by
    have hcount (x : ℝ) (hx : 1 ≤ x) :
        ((S.filter (fun i => d i ≤ x)).card:ℝ) ≤ x*(H*(0.164*log N)+H*log x) := by
      refine scaled_count zc Z _ hN hl hh hz hh' hy hy' hx ?_
      intro i hi
      exact (div_le_iff₀' hh₀).mp ((le_max_right _ _).trans (mem_filter.mp hi).2)
    have ht := layer d (by positivity : 0 ≤ H*(0.164*log N)) hh₀.le
      (fun i (_ : i ∈ S) => le_max_left _ _) hcount
    refine le_trans (b:=∑ i ∈ S, c*w*(1/(d i)^2)) (sum_le_sum fun i _ => ?_) ?_
    · exact kernel_control (log X) y hw rfl (Z.zero i)
        (riemannHypothesisProp_iff_criticalStripZeros.mp (riemannHypothesisProp_iff_mathlib.mpr rh)
          _ (Z.mem_strip i))
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hw' : w ≤ 0.002 := by
    have := (le_div_iff₀ hw).mp hh
    linarith
  have hnorm : √X*c ≤ 1.01 := by
    have he : √X*c = exp (w/2) := by
      unfold c
      rw [← exp_log (sqrt_pos.mpr hX),log_sqrt hX.le,← exp_add]
      congr 1
      ring
    rw [he]
    have hlw := Real.add_one_le_exp (-(w/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (by positivity)] at hlw
    nlinarith [mul_le_mul_of_nonneg_right hw' (exp_pos (w/2)).le]
  refine (mul_le_mul_of_nonneg_left (tsum_bound _ (by positivity) hbound)
    (sqrt_nonneg X)).trans ?_
  rw [show √X * (c*w*(2*(H*(0.164*log N)+H))) =
      (√X*c)*(4*(0.164*log N+1)) by unfold H; field_simp; ring]
  nlinarith only [hl,hnorm,mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ 4*(0.164*log N+1))]

set_option maxHeartbeats 1000000 in
lemma trivial_bound {X w : ℝ} (hX : 0 < X) (hu : 4 ≤ log X) (hw : 0 < w) (hw' : w ≤ 1)
    (y : ℝ) :
    √X * ‖∑' n, kernel (log X) w (trivialZetaZero n-shift y)‖ ≤ 1 := by
  have hx := sqrt_pos.mpr hX
  have hX' : √X * exp (-(log X-w)) ≤ 1 := by
    rw [← exp_log hx, log_sqrt hX.le, ← exp_add, exp_le_one_iff]
    linarith
  have hterm (n : ℕ) : √X*‖kernel (log X) w (trivialZetaZero n-shift y)‖ ≤
      (1/2:ℝ)^(n+1) := by
    let s := trivialZetaZero n-shift y
    have he : s.re = (trivialZetaZero n).re-1 := by unfold s; rw [Complex.sub_re,shift_re]
    have hs : s.re < 0 := by rw [he,re_trivialZetaZero]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hn : s ≠ 0 := fun h => by rw [h,Complex.zero_re] at hs; exact lt_irrefl _ hs
    refine (mul_le_mul_of_nonneg_left (kernel_bounds (log X) hw hs.le hn).1 hx.le).trans ?_
    rw [he,sub_mul,one_mul,sub_eq_add_neg (_ * _) _,exp_add,
      show √X*(exp ((trivialZetaZero n).re*(log X-w))*exp (-(log X-w))*w) =
        (√X*exp (-(log X-w)))*w*exp ((trivialZetaZero n).re*(log X-w)) by ring]
    exact (mul_le_of_le_one_left (exp_pos _).le
      (mul_le_one₀ hX' hw.le hw')).trans (exp_re_trivialZetaZero_le_half_pow n (by linarith))
  rw [← le_div_iff₀' hx]
  refine tsum_bound _ (by positivity) fun S => (le_div_iff₀' hx).mpr ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [pow_succ,← Finset.sum_mul]
  have hh := hs.summable.sum_le_tsum S (fun i _ => by positivity)
  rw [hs.tsum_eq] at hh
  linarith

set_option maxHeartbeats 1000000 in
theorem prime_formula_bound (zc : znZ) (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N : ℕ} {X w y : ℝ} (hN : (0:ℝ) < N) (hX : 0 < X) (hu : 4 ≤ log X)
    (hl : 2000 ≤ log N) (hw : 0 < w) (hh : 1000 ≤ 2/w) (hz : smallMass Z ≤ 2/w)
    (hh' : 2/w ≤ √N) (hy : 0 < y) (hy' : y ≤ √N) (hNX : exp (log X+w) ≤ N) :
    √X * ‖(∑ n ∈ Icc 1 N, powMul (-(shift y)) (fun j => (Λ j:ℂ)) n *
      (tent w (log n-log X):ℂ)) - kernel (log X) w (1-shift y)‖ ≤ 0.67*log N + 1 := by
  have h₁ : shift y ≠ 1 := by
    intro h
    have e := congrArg Complex.im h
    rw [shift_im,Complex.one_im] at e
    linarith
  have hζ := riemannZeta_ne_zero_of_one_le_re (s:=shift y) (by simp)
  have hw' : w ≤ 1 := by linarith [(le_div_iff₀ hw).mp hh]
  rw [tent_formula Z h₁ hζ (by linarith : w ≤ log X) hw hNX,
    show ∀ a b c : ℂ, a-b-c-a = -(b+c) by intros; ring, norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (spectral_bound zc rh Z hN hX hl hw hh hz hh' hy.le hy')
    (trivial_bound hX hu hw hw' y)

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory
open Complex (I)

def shape (s : ℂ) (u w v : ℝ) := Complex.exp (s*v) * (tent w (v-u):ℂ)

set_option maxHeartbeats 1100000 in
lemma shape_cont (s : ℂ) (u w : ℝ) : Continuous (shape s u w) := by
  unfold shape tent
  fun_prop

set_option maxHeartbeats 1100000 in
private lemma linear_integral {s : ℂ} (hs : s ≠ 0) (a b c : ℝ) :
    (∫ t in a..b, Complex.exp (s*t)*((t-c:ℝ):ℂ)) =
      Complex.exp (s*b) * (((b-c:ℝ):ℂ)*s-1)/s^2 -
      Complex.exp (s*a) * (((a-c:ℝ):ℂ)*s-1)/s^2 := by
  let G (t : ℝ) := Complex.exp (s*t) * (((t-c:ℝ):ℂ)*s-1)/s^2
  have hd (t : ℝ) : HasDerivAt G (Complex.exp (s*t)*((t-c:ℝ):ℂ)) t := by
    have h₁ := ((hasDerivAt_id' t).ofReal_comp.const_mul s).cexp
    have h₂ := ((((hasDerivAt_id' t).sub_const c).ofReal_comp).mul_const s).sub_const 1
    refine ((h₁.mul h₂).div_const (s^2)).congr_deriv ?_
    simp only [Complex.ofReal_one]
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

set_option maxHeartbeats 1100000 in
theorem shape_integral {s : ℂ} (hs : s ≠ 0) {u w a b : ℝ} (hw : 0 < w)
    (ha : a ≤ u-w) (hb : u+w ≤ b) :
    (∫ v in a..b, shape s u w v) = kernel u w s := by
  have hc (x y : ℝ) : IntervalIntegrable (shape s u w) volume x y := (shape_cont s u w).intervalIntegrable x y
  have hlo : (∫ v in a..(u-w), shape s u w v) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := a) (b := u-w)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le ha] at hx
    simp [shape,tent_eq_zero hw (by linarith [neg_le_abs (x-u),hx.2] : w ≤ |x-u|)]
  have hhi : (∫ v in (u+w)..b, shape s u w v) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := u+w) (b := b)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le hb] at hx
    simp [shape,tent_eq_zero hw (by linarith [le_abs_self (x-u),hx.1] : w ≤ |x-u|)]
  have hleft : (∫ v in (u-w)..u, shape s u w v) =
      (∫ v in (u-w)..u, Complex.exp (s*v)*((v-(u-w):ℝ):ℂ))/(w:ℂ) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith : u-w ≤ u)] at hv
    have he : tent w (v-u) = (v-(u-w))/w := by
      rw [tent,abs_of_nonpos (sub_nonpos.mpr hv.2),
        max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr (by linarith [hv.1])))]
      field_simp
      <;> ring
    rw [shape,he,Complex.ofReal_div,mul_div_assoc]
  have hright : (∫ v in u..(u+w), shape s u w v) =
      -((∫ v in u..(u+w), Complex.exp (s*v)*((v-(u+w):ℝ):ℂ))/(w:ℂ)) := by
    rw [← intervalIntegral.integral_div,← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith : u ≤ u+w)] at hv
    have he : tent w (v-u) = -((v-(u+w))/w) := by
      rw [tent,abs_of_nonneg (sub_nonneg.mpr hv.1),
        max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr (by linarith [hv.2])))]
      field_simp
      <;> ring
    rw [shape,he,Complex.ofReal_neg,Complex.ofReal_div,mul_neg,mul_div_assoc]
  have h₀ : Complex.exp (s*(u:ℂ)) =
      Complex.exp (s*((u-w:ℝ):ℂ))*Complex.exp (s*w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc a (u-w)) (hc (u-w) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (u-w) u) (hc u b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc u (u+w)) (hc (u+w) b),
    hlo,hhi,hleft,hright,linear_integral hs,linear_integral hs,
    show Complex.exp (s*((u+w:ℝ):ℂ)) = Complex.exp (s*u)*Complex.exp (s*w) by
      rw [Complex.ofReal_add,mul_add,Complex.exp_add],h₀,kernel]
  push_cast
  ring

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory

set_option maxHeartbeats 950000 in
lemma tent_lip {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    |tent w a - tent w b| ≤ |a-b|/w := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hw]
  exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq (abs_sub_comm _ _)) hw.le

set_option maxHeartbeats 950000 in
lemma shape_norm {s : ℂ} (hs : s.re = 0) {w : ℝ} (hw : 0 < w) (u x : ℝ) :
    ‖shape s u w x‖ ≤ 1 := by
  rw [shape,norm_mul,Complex.norm_exp,Complex.mul_re,hs,Complex.ofReal_im,mul_zero,
    zero_mul,sub_zero,exp_zero,one_mul,Complex.norm_real,norm_eq_abs,
    abs_of_nonneg (tent_le hw _).1]
  exact (tent_le hw _).2

set_option maxHeartbeats 950000 in
lemma shape_lip {s : ℂ} (hs : s.re = 0) {w : ℝ} (hw : 0 < w) (u x y : ℝ) :
    ‖shape s u w x - shape s u w y‖ ≤ (‖s‖+1/w)*|x-y| := by
  have h₀ (v : ℝ) : (s * v).re = 0 := by simp [Complex.mul_re,hs]
  have he (v : ℝ) : ‖Complex.exp (s*v)‖ = 1 := by rw [Complex.norm_exp,h₀,exp_zero]
  have hdiff : ‖Complex.exp (s*x) - Complex.exp (s*y)‖ ≤ ‖s‖*|x-y| := by
    rw [show Complex.exp (s*x)-Complex.exp (s*y) =
        (Complex.exp (s*((x-y:ℝ):ℂ))-1)*Complex.exp (s*y) by
          rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub,← mul_add,sub_add_cancel],
        norm_mul,he,mul_one]
    refine (exp_step (h₀ _).le).trans_eq ?_
    rw [norm_mul,Complex.norm_real,norm_eq_abs]
  rw [shape,shape,show ∀ a b c d : ℂ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,he,one_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    norm_eq_abs,norm_eq_abs,abs_of_nonneg (tent_le hw _).1,add_mul]
  refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (tent_le hw _).2).trans hdiff) ?_
  simpa [sub_sub_sub_cancel_right,div_eq_mul_inv,mul_comm] using tent_lip hw (x-u) (y-u)

set_option maxHeartbeats 950000 in
private lemma log_mesh {a : ℝ} (ha : 0 < a) :
    0 ≤ log (a+1)-log a ∧ log (a+1)-log a ≤ 1/a ∧
    |1/a - (log (a+1)-log a)| ≤ 1/a^2 := by
  have hb := log_le_sub_one_of_pos (by positivity : 0 < (a+1)/a)
  rw [log_div (by positivity) ha.ne',div_sub_one ha.ne',add_sub_cancel_left] at hb
  have hc := log_le_sub_one_of_pos (by positivity : 0 < a/(a+1))
  rw [log_div ha.ne' (by positivity),div_sub_one (by positivity)] at hc
  refine ⟨sub_nonneg.mpr (log_le_log ha (by linarith)),hb,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  rw [show a-(a+1) = -1 by ring,neg_div] at hc
  have h : 1/a - 1/(a+1) ≤ 1/a^2 := by field_simp; linarith
  linarith

set_option maxHeartbeats 950000 in
private lemma cell {N a u w : ℝ} (hn : 1 ≤ N) (ha : N/4 ≤ a) (hw : 0 < w)
    (hh : 2/w ≤ √N) {s : ℂ} (hs : s.re = 0) (ht : ‖s‖ ≤ √N) :
    ‖shape s u w (log a)/(a:ℂ) - ∫ v in log a..log (a+1), shape s u w v‖ ≤
      48*√N/N^2 := by
  have ha0 : 0 < a := by linarith
  let l := log (a+1)-log a
  obtain ⟨hl,hl',habs⟩ := log_mesh ha0
  have hlog : log a ≤ log (a+1) := by linarith
  have he : 1/w ≤ √N := (div_le_div_of_nonneg_right (by norm_num) hw.le).trans hh
  let f := shape s u w
  have h₁ : ‖f (log a)/(a:ℂ) - ∫ _v in log a..log (a+1), f (log a)‖ ≤ 1/a^2 := by
    rw [intervalIntegral.integral_const,Complex.real_smul,
      show f (log a)/(a:ℂ) - ((log (a+1)-log a:ℝ):ℂ)*f (log a) =
        (((1/a - (log (a+1)-log a):ℝ)):ℂ)*f (log a) by push_cast; ring,
      norm_mul,Complex.norm_real,norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shape_norm hs hw _ _)).trans habs
  have h₂ : ‖(∫ _v in log a..log (a+1), f (log a)) -
      ∫ v in log a..log (a+1), f v‖ ≤ (2*√N)*(1/a)*(1/a) := by
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      ((shape_cont s u w).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(2*√N)*(1/a)) ?_).trans ?_
    · intro v hv
      rw [Set.uIoc_of_le hlog] at hv
      refine (shape_lip hs hw u (log a) v).trans (mul_le_mul (by linarith) ?_
        (abs_nonneg _) (by positivity))
      rw [abs_of_nonpos (by linarith [hv.1] : log a-v ≤ 0)]
      linarith [hv.2]
    · rw [abs_of_nonneg hl]
      nlinarith only [mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ 2*√N*(1/a))]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ _v in log a..log (a+1), f (log a)) _).trans
    ((add_le_add h₁ h₂).trans ?_)
  have hn0 : 0 < N := by linarith
  have hs1 := one_le_sqrt.mpr hn
  calc
    _ = (1+2*√N)/a^2 := by ring
    _ ≤ (3*√N)/(N/4)^2 := by gcongr; linarith
    _ = _ := by ring

set_option maxHeartbeats 950000 in
lemma pole_grid {N : ℕ} {X w : ℝ} (hn : (200:ℝ) ≤ N) (hX : X = (N:ℝ)/2)
    (hu : 4 ≤ log X) (hw : 0 < w) (hh : 2/w ≤ √N) (hw' : w ≤ 0.01)
    {s : ℂ} (hs : s.re = 0) (ht : ‖s‖ ≤ √N) (hs0 : s ≠ 0) :
    √X * ‖(∑ n ∈ Icc 1 N, shape s (log X) w (log n)/(n:ℂ)) -
       kernel (log X) w s‖ ≤ 48 := by
  have hN : (0:ℝ) < N := by linarith
  have hx : 0 < X := by linarith
  let F := shape s (log X) w
  let t (n : ℕ) := log n
  have ht0 : t 1 ≤ log X-w := by simp [t]; linarith
  have ht1 : log X+w ≤ t (N+1) := by
    have h := log_le_log hN (by push_cast; linarith : (N:ℝ) ≤ (↑(N+1:ℕ):ℝ))
    have he : log (N:ℝ) = log X + log 2 := by rw [← log_mul hx.ne' (by norm_num)]; congr 1; linarith
    unfold t
    linarith [log_two_gt_d9]
  have hsint : (∑ n ∈ Icc 1 N, ∫ v in t n..t (n+1), F v) = kernel (log X) w s := by
    rw [show Icc 1 N = Ico 1 (N+1) by ext i; simp only [mem_Icc,mem_Ico]; omega]
    refine (intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_left 1 N)
      (fun n _ => (shape_cont s (log X) w).intervalIntegrable (t n) (t (n+1)))).trans ?_
    exact shape_integral hs0 hw ht0 ht1
  have herr (n : ℕ) (h : n ∈ Icc 1 N) :
      ‖F (t n)/(n:ℂ) - ∫ v in t n..t (n+1), F v‖ ≤ 48*√N/(N:ℝ)^2 := by
    have hn₁ := (mem_Icc.mp h).1
    have hn₀ : (0:ℝ) < n := by positivity
    by_cases hlarge : (N:ℝ)/4 ≤ n
    · simpa only [t,F,Nat.cast_add,Nat.cast_one,Complex.ofReal_natCast] using
        cell (u:=log X) (by linarith : (1:ℝ) ≤ N) hlarge hw hh hs ht
    have hle : t n ≤ t (n+1) := log_le_log hn₀ (by push_cast; linarith)
    have hlo : t (n+1) ≤ log X-w := by
      have h' := log_le_log (by positivity : (0:ℝ) < (↑(n+1:ℕ):ℝ))
        (by push_cast; linarith : (↑(n+1:ℕ):ℝ) ≤ X*(3/4))
      have ht' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
      rw [log_mul hx.ne' (by norm_num)] at h'
      unfold t
      linarith
    have hzero (x : ℝ) (hl : x ≤ t (n+1)) : F x = 0 := by
      have := tent_eq_zero hw (by linarith [neg_le_abs (x-log X)] : w ≤ |x-log X|)
      simp [F,shape,this]
    have he : (∫ v in t n..t (n+1), F v) = 0 := by
      rw [← intervalIntegral.integral_zero (μ:=volume) (a:=t n) (b:=t (n+1))]
      exact intervalIntegral.integral_congr fun v hv => hzero v
        (by rw [Set.uIcc_of_le hle] at hv; exact hv.2)
    rw [hzero _ hle,he,zero_div,sub_zero,norm_zero]
    positivity
  rw [← hsint,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum herr)) (sqrt_nonneg X)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith : X ≤ N)) (by positivity)).trans_eq ?_
  have hsq := Real.sq_sqrt hN.le
  field_simp
  <;> nlinarith

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset TriangleLogSavingN04cV2 AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.DirichletSeries
open scoped ArithmeticFunction.vonMangoldt

def twisted (N : ℕ) (X w y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, ((Λ n-1:ℝ):ℂ) * (shape (1-shift y) (log X) w (log n)/(n:ℂ))

set_option maxHeartbeats 900000 in
lemma twist_identity (N : ℕ) (X w y : ℝ) :
    twisted N X w y =
    (∑ n ∈ Icc 1 N, powMul (-(shift y)) (fun j => (Λ j:ℂ)) n *
      (tent w (log n-log X):ℂ)) -
    ∑ n ∈ Icc 1 N, shape (1-shift y) (log X) w (log n)/(n:ℂ) := by
  rw [twisted,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Icc.mp hn).1
  have hn₀ : n ≠ 0 := by omega
  have hn₁ : (n:ℂ) ≠ 0 := by exact_mod_cast hn₀
  have he : (n:ℂ)^(-shift y) =
      Complex.exp ((1-shift y)*(log n:ℂ))/(n:ℂ) := by
    rw [show -shift y = (1-shift y)-1 by ring,Complex.cpow_sub _ _ hn₁,Complex.cpow_one,
      Complex.cpow_def_of_ne_zero hn₁,← Complex.ofReal_natCast n,← Complex.ofReal_log (by positivity)]
    rw [mul_comm]
  rw [powMul,ite_eq_right hn₀,he,shape]
  push_cast
  ring

set_option maxHeartbeats 900000 in
theorem twist_bound (zc : znZ) (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N : ℕ} {X w y : ℝ} (hn : (200:ℝ) ≤ N) (hX : X = (N:ℝ)/2)
    (hu : 4 ≤ log X) (hl : 5000 ≤ log N) (hw : 0 < w) (hh : 1000 ≤ 2/w)
    (hz : smallMass Z ≤ 2/w) (hh' : 2/w ≤ √N) (hy : 0 < y) (hy' : y ≤ √N) :
    √X * ‖twisted N X w y‖ ≤ 0.68*log N := by
  have hN : (0:ℝ) < N := by linarith
  have hx : 0 < X := by linarith
  have hw' : w ≤ 0.01 := by linarith [(le_div_iff₀ hw).mp hh]
  have hnx : exp (log X+w) ≤ N := by
    rw [← Real.le_log_iff_exp_le hN,show (N:ℝ) = X*2 by linarith,log_mul hx.ne' (by norm_num)]
    linarith [log_two_gt_d9]
  have hs : (1-shift y).re = 0 := by simp
  have he : ‖1-shift y‖ = y := by
    rw [shift,sub_sub_cancel,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,norm_eq_abs,abs_of_pos hy]
  have hp := prime_formula_bound zc rh Z hN hx hu (by linarith) hw hh hz hh' hy hy' hnx
  have hq := pole_grid hn hX hu hw hh' hw' hs (he.le.trans hy')
    (norm_pos_iff.mp (by rw [he]; exact hy))
  rw [twist_identity]
  refine (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub _ (kernel (log X) w (1-shift y)) _) (sqrt_nonneg X)).trans ?_
  rw [mul_add,norm_sub_rev (kernel (log X) w (1-shift y))]
  linarith only [hp,hq,hl]

end
end BZ03

namespace BZ03
noncomputable section
open Filter Real Finset MeasureTheory ND5 NC5 TriangleLogSavingN04cV2

def smoothed (p : Band) (n : ℕ) := z n * (tent (window p) (u p n):ℂ)

set_option maxHeartbeats 1100000 in
lemma step_integral {R d : ℝ} (hd : 0 ≤ d) (hr : 0 < R) (a : ℂ) :
    IntervalIntegrable (fun r => if d < r then a else 0) volume 0 R ∧
    (∫ r in (0:ℝ)..R, if d < r then a else 0) = ((R*tent R d:ℝ):ℂ)*a := by
  have hlo {b : ℝ} (h : 0 ≤ b) (hb : b ≤ d) :
      IntervalIntegrable (fun r => if d < r then a else 0) volume 0 b ∧
      (∫ r in (0:ℝ)..b, if d < r then a else 0) = 0 := by
    have he (x : ℝ) (hx : x ∈ Set.uIcc 0 b) : (if d < x then a else 0) = 0 := by
      rw [Set.uIcc_of_le h] at hx
      exact ite_eq_right (not_lt.mpr (hx.2.trans hb))
    exact ⟨(intervalIntegrable_const (c:=(0:ℂ))).congr (fun x hx => (he x (Set.Ioc_subset_Icc_self hx)).symm),
      (intervalIntegral.integral_congr he).trans (by simp)⟩
  rcases le_or_gt R d with h|h
  · rw [tent_eq_zero hr (h.trans (le_abs_self d)),mul_zero,Complex.ofReal_zero,zero_mul]
    exact hlo hr.le h
  have hhi : IntervalIntegrable (fun r => if d < r then a else 0) volume d R := by
    refine (intervalIntegrable_const (c:=a)).congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le h.le] at hx
    simp [hx.1]
  have hi : (∫ r in d..R, if d < r then a else 0) = (∫ _r in d..R, a) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r hr'
    rw [Set.uIoc_of_le h.le] at hr'
    simp [hr'.1]
  have he : R*tent R d = R-d := by
    rw [tent,abs_of_nonneg hd,max_eq_left (sub_nonneg.mpr ((div_le_one hr).mpr h.le))]
    field_simp
  refine ⟨(hlo hd le_rfl).1.trans hhi,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hlo hd le_rfl).1 hhi,
    (hlo hd le_rfl).2,zero_add,hi,intervalIntegral.integral_const,Complex.real_smul,he]

set_option maxHeartbeats 1100000 in
lemma average_id (p : Band) :
    IntervalIntegrable (coreSum p) volume 0 (log p.N^12) ∧
    (∫ r in (0:ℝ)..(log p.N^12), coreSum p r) =
      ((log p.N^12:ℝ):ℂ)*test p (smoothed p) (φ p) := by
  let R := log p.N^12
  have hr : 0 < R := by have := p.logs; unfold R; positivity
  let G (n : ℕ) (r : ℝ) := if ND5.dist p n < r then z n * φ p n else 0
  have he : coreSum p = fun r => ∑ n ∈ p.I, G n r := by
    ext r; rw [coreSum,ball,sum_filter]
  have hi (n : ℕ) (_ : n ∈ p.I) : IntervalIntegrable (G n) volume 0 R :=
    (step_integral (by unfold ND5.dist; positivity) hr _).1
  rw [he]
  constructor
  · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum p.I hi
  rw [intervalIntegral.integral_finsetSum hi,test,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hp := sqrt_pos.mpr p.pos
  have ht : tent R (ND5.dist p n) = tent (window p) (u p n) := by
    rw [tent,tent,abs_of_nonneg (by unfold ND5.dist; positivity : 0 ≤ ND5.dist p n)]
    unfold ND5.dist window R
    rw [div_div_eq_mul_div,mul_comm (√p.N)]
  rw [(step_integral (d:=ND5.dist p n) (by unfold ND5.dist; positivity) hr (z n*φ p n)).2,
    ht,smoothed,Complex.ofReal_mul]
  unfold R
  ring

variable {p : Band} {K D : ℝ}

set_option maxHeartbeats 1100000 in
lemma small_core (hs : Sieve p.N K) {r t : ℝ} (ht : 1 ≤ t) (hr : r ≤ t) :
    ‖coreSum p r‖ ≤ K*(√p.N*t) := by
  have hsub : ball p r ⊆ ball p t := by
    intro n hn
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,hj.trans_le hr⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg (z i))).trans
        (local_mass hs ht)))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (phi_one (mem_filter.mp hi).1)

set_option maxHeartbeats 1100000 in
lemma average_error (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (hd : 0 < D) (ht : Test p z (D*log p.N^2)) (hR : log p.N^12 ≤ √p.N)
    (he : p.η*log p.N^12 ≤ 1) :
    ‖P p - test p (smoothed p) (φ p)‖ ≤ (2*K+14400*D)*√p.N := by
  let R := log p.N^12
  let T := log p.N^6
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hT : 1 ≤ T := one_le_pow₀ hl
  have hTR : T ≤ R := pow_le_pow_right₀ hl (by decide : 6 ≤ 12)
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := hT0.trans_le hTR
  have hq := sqrt_pos.mpr p.pos
  have hP : P p = coreSum p R := by
    rw [P,coreSum,ball,sum_filter]
    exact sum_congr rfl fun n _ => by rw [middle_eq]; split <;> ring
  have close (r : ℝ) (hr : T ≤ r) (hr' : r ≤ R) :
      ‖test p z (φ p)-coreSum p r‖ ≤ 3600*D*√p.N := by
    have h₁ := core_error zc rh hd ht (hT0.trans_le hr) (hr'.trans hR)
      ((mul_le_mul_of_nonneg_left hr' p.he.le).trans he)
    exact le_of_mul_le_mul_right (h₁.trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl (by decide : 3 ≤ 6)).trans hr)
        (by positivity))) (hT0.trans_le hr)
  have far (r : ℝ) (hr : T ≤ r) (hr' : r ≤ R) :
      ‖P p-coreSum p r‖ ≤ 7200*D*√p.N := by
    rw [hP]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (test p z (φ p)) _).trans ?_
    rw [norm_sub_rev (coreSum p R)]
    linarith only [close R hTR le_rfl,close r hr hr']
  have near (r : ℝ) (hr : r ≤ T) :
      ‖P p-coreSum p r‖ ≤ (2*K+7200*D)*√p.N*T := by
    have h := norm_sub_le_norm_sub_add_norm_sub (P p) (coreSum p T) (coreSum p r)
    have hu := le_mul_of_one_le_right (by positivity : 0 ≤ 7200*D*√p.N) hT
    linarith only [h,hu,far T le_rfl hTR,norm_sub_le (coreSum p T) (coreSum p r),
      small_core hs hT le_rfl,small_core hs hT hr]
  let g (r : ℝ) := P p - coreSum p r
  obtain ⟨hi,hi'⟩ := average_id p
  have hg : IntervalIntegrable g volume 0 R := intervalIntegrable_const.sub hi
  have ha : ‖∫ r in (0:ℝ)..T, g r‖ ≤ (2*K+7200*D)*√p.N*T*T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=(2*K+7200*D)*√p.N*T) (fun r hr => near r (by
        rw [Set.uIoc_of_le hT0.le] at hr; exact hr.2))).trans_eq ?_
    rw [sub_zero,abs_of_pos hT0]
  have hb : ‖∫ r in T..R, g r‖ ≤ 7200*D*√p.N*R := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=7200*D*√p.N) (fun r hr => by
        rw [Set.uIoc_of_le hTR] at hr; exact far r hr.1.le hr.2)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hTR)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hT0.le) (by positivity)
  have heq : (∫ r in (0:ℝ)..R, g r) =
      (R:ℂ)*(P p - test p (smoothed p) (φ p)) := by
    unfold g R
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const,hi',sub_zero,Complex.real_smul,mul_sub]
  apply le_of_mul_le_mul_left _ hR0
  rw [← abs_of_pos hR0,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,← heq]
  have h₁ : IntervalIntegrable g volume 0 T := hg.mono_set (by
    rw [Set.uIcc_of_le hT0.le,Set.uIcc_of_le hR0.le]; exact Set.Icc_subset_Icc le_rfl hTR)
  have h₂ : IntervalIntegrable g volume T R := hg.mono_set (by
    rw [Set.uIcc_of_le hTR,Set.uIcc_of_le hR0.le]; exact Set.Icc_subset_Icc hT0.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
  unfold R T
  ring

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset ND5 NC5
variable {p : Band}

set_option maxHeartbeats 900000 in
lemma center_iff {n : ℕ} (hn : n ∈ p.I) :
    n ∈ centerSet p ↔ |u p n| < window p := by
  rw [centerSet,ball,mem_filter,and_iff_right hn,window,lt_div_iff₀' (sqrt_pos.mpr p.pos)]
  rfl

set_option maxHeartbeats 900000 in
lemma outside {n : ℕ} (hn : n ∈ Icc 1 p.N) (ho : n ∉ p.I) (hw : 2*window p ≤ p.η) :
    tent (window p) (log n-log p.X) = 0 := by
  apply tent_eq_zero (window_pos p)
  by_contra! h
  apply ho
  have h₁ := (mem_Icc.mp hn).1
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hx : 0 < p.X := by linarith [p.x]
  have hq := p.he1
  rw [← log_div hn₀.ne' hx.ne'] at h
  obtain ⟨hlo,hhi⟩ := abs_lt.mp h
  rw [Band.I,p.hI,mem_filter]
  refine ⟨hn,?_⟩
  have hu := log_le_sub_one_of_pos (div_pos hn₀ hx)
  have hv := log_le_sub_one_of_pos (div_pos hx hn₀)
  rw [← inv_div,log_inv,inv_div] at hv
  have ha := (lt_div_iff₀ hx).mp (by linarith : 1-p.η < (n:ℝ)/p.X)
  have hb := (lt_div_iff₀ hn₀).mp (by linarith : 1-p.η/2 < p.X/(n:ℝ))
  have hh : (1:ℝ) ≤ (1+p.η)*(1-p.η/2) := by nlinarith [p.he]
  constructor
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_right hh hn₀.le,
      mul_lt_mul_of_pos_left hb (by linarith [p.he] : 0 < 1+p.η)]

set_option maxHeartbeats 900000 in
lemma weight_diff {n : ℕ} (hn : n ∈ centerSet p) :
    |tap p n / √n - √p.X / n| ≤ 10*window p/√p.N := by
  have hi := (mem_filter.mp hn).1
  have hu := (center_iff hi).mp hn
  have hx : 0 < p.X := by linarith [p.x]
  have hp := sqrt_pos.mpr p.pos
  have hn₀ := p.npos hi
  have hq := sqrt_pos.mpr hn₀
  have hw := window_pos p
  have ht : |tap p n - 1| ≤ window p := by
    have h := sinc_lip (π*u p n/p.L) 0
    rw [sinc_zero,sub_zero,show π*u p n/p.L = π/p.L*u p n by ring,abs_mul] at h
    refine le_trans ?_ ((mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)).trans hu.le)
    simpa only [tap,show π*u p n/p.L = π/p.L*u p n by ring] using h
  have h₁ : |tap p n - 1|/√n ≤ 2*window p/√p.N := by
    rw [div_le_div_iff₀ hq hp]
    nlinarith only [mul_le_mul_of_nonneg_right ht hp.le,
      mul_le_mul_of_nonneg_left (sqrt_lb hi) hw.le]
  have h₂ : |√n-√p.X| ≤ 2*√p.N*window p := by
    have hsq : |√n-√p.X| * (√n+√p.X) = |(n:ℝ)-p.X| := by
      rw [← abs_of_pos (by positivity : 0 < √n+√p.X),← abs_mul,mul_comm (√n-√p.X),← sq_sub_sq,
        Real.sq_sqrt hn₀.le, Real.sq_sqrt hx.le]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √n+√p.X)
    rw [hsq]
    refine (near_center hn).trans ?_
    have he : log p.N^12 = √p.N*window p := by
      unfold window; rw [mul_div_cancel₀ _ hp.ne']
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left
      (by linarith [sqrt_lb hi,sqrt_nonneg p.X] : √p.N ≤ 2*(√n+√p.X))
      (by positivity : 0 ≤ √p.N*window p)]
  have h₃ : |√n-√p.X| / n ≤ 8*window p/√p.N := by
    rw [div_le_div_iff₀ hn₀ hp]
    refine (mul_le_mul_of_nonneg_right h₂ hp.le).trans ?_
    rw [show 2*√p.N*window p*√p.N = 2*p.N*window p by
      rw [show 2*√p.N*window p*√p.N = 2*(√p.N)^2*window p by ring,sq_sqrt p.pos.le]]
    nlinarith only [mul_le_mul_of_nonneg_right (p.lower hi) hw.le]
  have he : tap p n / √n - √p.X / n = (tap p n - 1)/√n + (√n - √p.X)/n := by
    field_simp
    <;> nlinarith [sq_sqrt hn₀.le]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hq,abs_of_pos hn₀]
  exact (add_le_add h₁ h₃).trans_eq (by ring)

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset ND5 NC5 TriangleLogSavingN04cV2 AnalyticNumberTheory.RiemannZeta
variable {p : Band} {K D : ℝ}

def mainAtom (p : Band) (y : ℝ) (n : ℕ) :=
  z n * (tent (window p) (u p n):ℂ) * sn13E (y*u p n) * ((√p.X/n:ℝ):ℂ)

set_option maxHeartbeats 1100000 in
lemma main_id (p : Band) (y : ℝ) (hw : 2*window p ≤ p.η) :
    ∑ n ∈ p.I, mainAtom p y n =
      ((√p.X:ℝ):ℂ)*sn13E (-(y*log p.X))*twisted p.N p.X (window p) y := by
  have hsub : p.I ⊆ Icc 1 p.N := by
    rw [Band.I,p.hI]
    exact filter_subset _ _
  rw [twisted,Finset.mul_sum]
  refine (sum_congr (s₂:=p.I) rfl (g:=fun n => ((√p.X:ℝ):ℂ)*sn13E (-(y*log p.X)) *
    (z n*(shape (1-shift y) (log p.X) (window p) (log n)/(n:ℂ)))) ?_).trans (sum_subset hsub ?_)
  · intro n hn
    have he : sn13E (y*u p n) = sn13E (-(y*log p.X)) *
        Complex.exp ((1-shift y)*(log n:ℂ)) := by
      rw [sn13E,sn13E,← Complex.exp_add,shift,u_eq hn,p.hL]
      congr 1
      push_cast
      ring
    rw [mainAtom,he,u_eq hn,p.hL,shape]
    push_cast
    ring
  · intro n hn ho
    simp [shape,outside hn ho hw]

set_option maxHeartbeats 1100000 in
lemma point_error {n : ℕ} (y : ℝ) (hn : n ∈ p.I) :
    ‖wt (smoothed p) (tap p) n * atom p y n - mainAtom p y n‖ ≤
      if ND5.dist p n < log p.N^12 then ‖z n‖ * (10*window p/√p.N) else 0 := by
  by_cases h : ND5.dist p n < log p.N^12
  · rw [ite_eq_left h]
    have hc : n ∈ centerSet p := mem_filter.mpr ⟨hn,h⟩
    have he : wt (smoothed p) (tap p) n * atom p y n - mainAtom p y n =
        z n*(tent (window p) (u p n):ℂ)*sn13E (y*u p n)*
          ((tap p n / √n - √p.X/n : ℝ):ℂ) := by
      unfold wt smoothed atom mainAtom
      push_cast
      ring
    rw [he,norm_mul,norm_mul,norm_mul,sn13En,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (tent_le (window_pos p) _).1]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (tent_le (window_pos p) _).2)
      (weight_diff hc) (abs_nonneg _) (norm_nonneg _)
  · have h' : window p ≤ |u p n| := by
      rw [window,div_le_iff₀' (sqrt_pos.mpr p.pos)]
      exact le_of_not_gt h
    simp [h,wt,smoothed,mainAtom,tent_eq_zero (window_pos p) h']

set_option maxHeartbeats 1100000 in
lemma atom_estimate (zc : znZ) (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (hk : 0 < K) (hs : Sieve p.N K) (hl : 5000 ≤ log p.N)
    (hw : 2*window p ≤ p.η) (hh : 1000 ≤ 2/window p) (hz : smallMass Z ≤ 2/window p)
    (hh' : 2/window p ≤ √p.N) (hr : log p.N^24 ≤ √p.N)
    {y : ℝ} (hy : y ∈ p.Γ) :
    ‖test p (wt (smoothed p) (tap p)) (atom p y)‖ ≤ 0.68*log p.N + 10*K := by
  obtain ⟨h₁,h₂,_⟩ := (p.hg y).mp hy
  have h₃ : 0 < y := by linarith [p.hA]
  have h₄ : 4 ≤ log p.X := by rw [← p.hL]; exact p.hL4
  have h₅ : 1 ≤ log p.N := by linarith
  have hn := sqrt_pos.mpr p.pos
  have he := twist_bound zc rh Z p.nlarge p.hX h₄ hl (window_pos p) hh hz hh' h₃ (h₂.trans p.hB)
  refine (norm_le_norm_sub_add _ (∑ n ∈ p.I, mainAtom p y n)).trans ?_
  rw [add_comm (0.68*_)]
  refine add_le_add ?_ ?_
  · rw [test,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n h => point_error y h).trans ?_)
    rw [← sum_filter,← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (local_mass hs (one_le_pow₀ h₅ (n:=12)))
      (by have := window_pos p; positivity : 0 ≤ 10*window p/√p.N)).trans ?_
    rw [window]
    field_simp
    <;> nlinarith only [hr]
  · rw [main_id p y hw,norm_mul,norm_mul,sn13En,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact he

set_option maxHeartbeats 1100000 in
theorem center_estimate (zc : znZ) (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (hk : 0 < K) (hs : Sieve p.N K) (hl : 5000 ≤ log p.N)
    (hw : 2*window p ≤ p.η) (hh : 1000 ≤ 2/window p) (hz : smallMass Z ≤ 2/window p)
    (hh' : 2/window p ≤ √p.N) (hr : log p.N^24 ≤ √p.N) (he : p.η*log p.N^12 ≤ 1)
    (hd : 0 < D) (ht : Test p z (D*log p.N^2))
    (hm : (∑ y ∈ p.Γ, (znM y:ℝ)) ≤ √p.X/4) :
    ‖P p‖ ≤ (2*K+14400*D)*√p.N + (√p.X/4)*(0.68*log p.N+10*K) := by
  have h₁ : 1 ≤ log p.N := by linarith
  have hR := (pow_le_pow_right₀ h₁ (by decide : 12 ≤ 24)).trans hr
  refine (norm_le_norm_sub_add _ (test p (smoothed p) (φ p))).trans
    (add_le_add (average_error zc rh hk hs hd ht hR he) ?_)
  rw [test_sum,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=(∑ y ∈ p.Γ, (znM y:ℝ))*(0.68*log p.N+10*K)) ?_
    (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun y hy => ?_
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (atom_estimate zc rh Z hk hs hl hw hh hz hh' hr hy) (by positivity)

end
end BZ03

namespace BZ03
noncomputable section
open Finset MeasureTheory TriangleLogSavingN04cV2
-- Adapted from the verified N04cV2.Sec3 sum_znM_div_bound.
-- We retain the difference of the two antiderivative values.
set_option maxHeartbeats 1050000 in
lemma sharp_reciprocal (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ} {A B : ℝ} {N : ℕ}
    (hl : 10000000 ≤ Real.log N)
    (hlA : 0.249 * Real.log N ≤ Real.log (A/(2*Real.pi)))
    (hlB : Real.log (B/(2*Real.pi)) ≤ Real.log N/2)
    (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ∑ y ∈ Γ, (znM y : ℝ) / y ≤ 0.0151 * (Real.log N) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlN : 2 ≤ Real.log N := by
    have : Real.exp 2 ≤ 10 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num))
            (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le (by norm_num)
        _ ≤ 10 := by norm_num
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by linarith [ha, hab, hbN]))
  have hg : ∀ t ∈ Set.uIcc A B, HasDerivAt (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ((hasDerivAt_inv (hA0.trans_le ht.1).ne').congr_deriv (by ring)).ofReal_comp
  have hg' : ContinuousOn (fun t : ℝ => ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_pow 2 (s := Set.Icc A B)).inv₀ fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne').neg)
  have habel := abel_sum_eq hA0 hab (fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩) hg hg'
  have hsum_norm : ∑ y ∈ Γ, (znM y : ℝ) / y = ‖∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ)‖ := by
    have heq : ∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ) = ((∑ y ∈ Γ, (znM y : ℝ) / y : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    refine Finset.sum_nonneg fun y hy => div_nonneg (Nat.cast_nonneg _) (by linarith [((hΓ y).mp hy).1])
  have hI1 : ‖∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ)‖ ≤ 0.015 * (Real.log N) ^ 2 := by
    have heq : ∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ) = ((∫ t in A..B, znD t / t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    let F (t : ℝ) := (Real.log (t / (2 * Real.pi))) ^ 2 / (4 * Real.pi)
    have hder : ∀ t ∈ Set.uIcc A B, HasDerivAt F (znD t / t) t := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 < t := hA0.trans_le ht.1
      have hd := (((hasDerivAt_id t).div_const (2 * Real.pi)).log (div_ne_zero ht0.ne' (by positivity))).pow 2 |>.div_const (4 * Real.pi)
      refine hd.congr_deriv ?_
      simp only [id_eq]; unfold znD; field_simp [ht0.ne', Real.pi_ne_zero]; ring
    have hcc : ContinuousOn (fun t => znD t / t) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.div ?_ continuousOn_id fun t ht => (hA0.trans_le ht.1).ne'
      exact (((continuousOn_id (s := Set.Icc A B)).div_const _).log fun t ht =>
        div_ne_zero (hA0.trans_le ht.1).ne' (by positivity)).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcc.intervalIntegrable]
    have hlogA : 0 ≤ Real.log (A / (2 * Real.pi)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])
    have hlogB1 : 0 ≤ Real.log (B / (2 * Real.pi)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])
    have hFAB : F A ≤ F B := by
      unfold F
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hab (by positivity)))) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hFAB)]
    unfold F
    rw [← sub_div,div_le_iff₀ (by positivity)]
    have h₁ := pow_le_pow_left₀ hlogB1 hlB 2
    have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 0.249*Real.log N) hlA 2
    nlinarith only [h₁,h₂,sq_nonneg (Real.log N),
      mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg (Real.log N))]
  have herr_bd := errE_bound Z rh (by linarith : 3 ≤ A) hbN hΓ
  have herr1 : ‖(errE Γ A B : ℂ) * ((B⁻¹ : ℝ) : ℂ)‖ ≤ 30 * Real.log N / A := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos hB0, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (herr_bd B ⟨hab, le_rfl⟩) hA0 hab
  have herr2 : ‖∫ t in A..B, (errE Γ A t : ℂ) * ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)‖ ≤ 30 * Real.log N / A := by
    have hdom : ∫ t in A..B, 30 * Real.log N / t ^ 2 ≤ 30 * Real.log N / A := by
      let G (t : ℝ) := -(30 * Real.log N / t)
      have hder : ∀ t ∈ Set.uIcc A B, HasDerivAt G (30 * Real.log N / t ^ 2) t := fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : t ≠ 0 := (hA0.trans_le ht.1).ne'
        refine ((hasDerivAt_inv ht0).const_mul (30 * Real.log N)).neg.congr_deriv ?_
        field_simp [ht0]
      have hcc : ContinuousOn (fun t : ℝ => 30 * Real.log N / t ^ 2) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcc.intervalIntegrable]
      dsimp only [G]
      linarith [show (0 : ℝ) ≤ 30 * Real.log N / B by positivity]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ ?_).trans hdom
    · refine ae_of_all _ fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos (hA0.trans ht.1)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (herr_bd t ⟨ht.1.le, ht.2⟩) (sq_nonneg t)
    · have hcc : ContinuousOn (fun t : ℝ => 30 * Real.log N / t ^ 2) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne'
      exact hcc.intervalIntegrable
  have hsmall : 30 * Real.log N / A ≤ 0.00005 * (Real.log N) ^ 2 := by
    have h1 : 30 / A ≤ 1 := by rw [div_le_one hA0]; linarith
    have h2 : 30 * Real.log N / A = (30 / A) * Real.log N := by ring
    nlinarith
  have hid : ∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ) =
      (∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ)) +
        ((errE Γ A B : ℂ) * ((B⁻¹ : ℝ) : ℂ) -
          ∫ t in A..B, (errE Γ A t : ℂ) * ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)) := by
    linear_combination habel
  rw [hsum_norm, hid]
  have htri := (norm_add_le _ _).trans
    (add_le_add hI1 ((norm_sub_le _ _).trans (add_le_add herr1 herr2)))
  linarith

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory TriangleLogSavingN04cV2
open Complex (I)

def wave (v t : ℝ) : ℂ := Complex.exp (I*((t*v:ℝ):ℂ))
def freq (v : ℝ) := I*(v:ℂ)

set_option maxHeartbeats 1300000 in
@[simp] lemma wave_norm (v t : ℝ) : ‖wave v t‖ = 1 := by simp [wave,Complex.norm_exp]
set_option maxHeartbeats 1300000 in
@[simp] lemma freq_norm (v : ℝ) : ‖freq v‖ = |v| := by simp [freq]
set_option maxHeartbeats 1300000 in
lemma wave_der (v t : ℝ) : HasDerivAt (wave v) (freq v*wave v t) t := by
  unfold wave freq
  exact (((hasDerivAt_id' t).mul_const v).ofReal_comp.const_mul I).cexp.congr_deriv
    (by simp; ring)

set_option maxHeartbeats 1300000 in
lemma oscillatory_integral {A B N v : ℝ} (ha : 100 ≤ A) (hab : A ≤ B)
    (hb : B ≤ N) (hv : 1 ≤ |v| *A) :
    ‖∫ t in A..B, (wave v t / (t:ℂ)) * (znD t:ℂ)‖ ≤ 2*log N := by
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  have hl : 0 ≤ log N := log_nonneg (by linarith)
  have ht {t : ℝ} (h : t ∈ Set.uIcc A B) : 0 < t := by
    rw [Set.uIcc_of_le hab] at h
    exact ha0.trans_le h.1
  let d (t : ℝ) := znD t / t
  let d' (t : ℝ) := (1/(2*π)-znD t)/t^2
  have hpos {t : ℝ} (h : A ≤ t) : 1/(2*π) ≤ znD t := by
    have ht0 := ha0.trans_le h
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2*π)
    rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_three,Real.pi_le_four,exp_pos 1]
  have hd (t : ℝ) (h : t ∈ Set.uIcc A B) : HasDerivAt d (d' t) t := by
    have ht₀ := ht h
    have h₁ := (((hasDerivAt_id' t).div_const (2*π)).log (div_ne_zero ht₀.ne' (by positivity))).div_const (2*π)
    refine (h₁.div (hasDerivAt_id' t) ht₀.ne').congr_deriv ?_
    unfold d' znD
    field_simp
    <;> ring
  have hd' : ContinuousOn d' (Set.uIcc A B) := by
    have h₁ := ((continuousOn_id (s:=Set.uIcc A B)).div_const (2*π)).log
      (fun t h => div_ne_zero (ht h).ne' (by positivity))
    exact (continuousOn_const.sub (h₁.div_const (2*π))).div (continuousOn_pow 2)
      (fun t h => pow_ne_zero 2 (ht h).ne')
  have hdA : 0 ≤ d A := div_nonneg ((by positivity : (0:ℝ) ≤ 1/(2*π)).trans
    (hpos le_rfl)) ha0.le
  have hdB : 0 ≤ d B := div_nonneg ((by positivity : (0:ℝ) ≤ 1/(2*π)).trans
    (hpos hab)) hb0.le
  have hdC (t : ℝ) (h : t ∈ Set.uIcc A B) :
      HasDerivAt (fun t => (d t:ℂ)) (d' t:ℂ) t := (hd t h).ofReal_comp
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdC (fun t _ => wave_der v t)
    (Complex.continuous_ofReal.comp_continuousOn hd').intervalIntegrable
    (Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _)
  have herr : ‖∫ t in A..B, (d' t:ℂ)*wave v t‖ ≤ d A-d B := by
    have he : (∫ t in A..B, -d' t) = d A-d B := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hd'.intervalIntegrable]
      ring
    rw [← he]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ ?_) hd'.neg.intervalIntegrable
    intro t h
    rw [norm_mul, wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hpos h.1.le)) (sq_nonneg t) : d' t ≤ 0)]
  have heq : freq v * (∫ t in A..B, (wave v t / (t:ℂ)) * (znD t:ℂ)) =
      ∫ t in A..B, (d t:ℂ)*(freq v * wave v t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by unfold d; push_cast; ring
  have hv0 : 0 < |v| := pos_of_mul_pos_left (by linarith : 0 < |v| *A) ha0.le
  apply le_of_mul_le_mul_left _ hv0
  rw [← freq_norm v,← norm_mul,heq,hi,freq_norm]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) herr).trans ?_)
  rw [norm_mul,norm_mul,wave_norm,wave_norm,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hdB,abs_of_nonneg hdA]
  have hlog : log (A/(2*π)) ≤ log N := log_le_log (by positivity)
    ((div_le_self ha0.le (by linarith [pi_gt_three])).trans (hab.trans hb))
  have hma : d A ≤ |v| *log N := by
    rw [show d A = znD A / A from rfl,div_le_iff₀ ha0]
    have hz : znD A ≤ log N :=
      (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ 2*π)).trans
        (div_le_self hl (by linarith [pi_gt_three]))
    nlinarith only [hz,mul_le_mul_of_nonneg_right hv hl]
  linarith

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory ND5 NC5 TriangleLogSavingN04cV2
variable {p : Band}

set_option maxHeartbeats 1200000 in
lemma b_le_n (p : Band) : p.B ≤ (p.N:ℝ) :=
  p.hB.trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith [p.nlarge]⟩)

set_option maxHeartbeats 1200000 in
lemma ordinates (p : Band) (y : ℝ) (hy : y ∈ p.Γ) : 10 ≤ y ∧ y ≤ √p.N := by
  obtain ⟨ha,hb,_⟩ := (p.hg y).mp hy
  exact ⟨p.hA.trans ha.le,hb.trans p.hB⟩

set_option maxHeartbeats 1200000 in
lemma prefix_approx (p : Band) {j : ℕ} (hj : j ∈ p.I) :
    ‖(∑ n ∈ Icc p.a j, f_c p.Γ p.X n) - ∫ t in (p.a:ℝ)..(j:ℝ), f_c p.Γ p.X t‖ ≤
      5*√p.N := by
  have hx : 0 < p.X := by linarith [p.x]
  have hq := sqrt_pos.mpr p.pos
  have ha : p.a ∈ p.I := mem_Icc.mpr ⟨le_rfl,p.hab⟩
  have ha₀ := p.npos ha
  have haj := (mem_Icc.mp hj).1
  have hab : (p.a:ℝ) ≤ j := by exact_mod_cast haj
  have hd := ftc_Ico_bound (f_c p.Γ p.X) (f_c' p.Γ p.X) p.a j haj
    (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_f_c hx (ha₀.trans_le ht.1))
    (f_c_continuousOn_deriv ha₀ hab hx).1
  have he : (∫ t in (p.a:ℝ)..(j:ℝ), ‖f_c' p.Γ p.X t‖) ≤ 4*√p.N := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4/√p.N) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (fc_bounds (X:=p.X) (by have := p.hN;omega : 16 ≤ p.N) (ordinates p)
        (mass_cap p) ((p.lower ha).trans ht.1.le)).2.1
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have hb : (j:ℝ) ≤ p.N := by exact_mod_cast p.nhi hj
      refine (mul_le_mul_of_nonneg_left (by linarith : (j:ℝ)-p.a ≤ p.N)
        (by positivity : 0 ≤ 4/√p.N)).trans_eq ?_
      field_simp
      <;> nlinarith [sq_sqrt p.pos.le]
  have hf := (fc_bounds (X:=p.X) (by have := p.hN;omega : 16 ≤ p.N)
    (ordinates p) (mass_cap p) (p.lower hj)).1
  rw [← sum_Ico_add_eq_sum_Icc haj,add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith only [p.sqrt,hf,hd,he])

set_option maxHeartbeats 1200000 in
lemma prefix_bound (zc : znZ) (rh : RiemannHypothesis) (ha : 100 ≤ p.A)
    {j : ℕ} (hj : j ∈ p.I) :
    ‖∑ n ∈ Icc p.a j, f_c p.Γ p.X n‖ ≤ 9*√p.N*log p.N^2 := by
  have hx : 0 < p.X := by linarith [p.x]
  have h₁ := p.npos (n:=p.a) (mem_Icc.mpr ⟨le_rfl,p.hab⟩)
  have h₂ : (p.a:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have h₃ : (j:ℝ) ≤ p.N := by exact_mod_cast p.nhi hj
  have h := W_c_norm_bound zc rh ha p.hAB (b_le_n p) hx h₁ h₂ h₃ p.hg
  have ht := one_le_pow₀ (by linarith [p.logs] : 1 ≤ log p.N) (n:=2)
  exact (norm_le_norm_sub_add _ (∫ t in (p.a:ℝ)..(j:ℝ), f_c p.Γ p.X t)).trans
    (by linarith only [h,prefix_approx p hj,mul_le_mul_of_nonneg_left ht (sqrt_nonneg (p.N:ℝ))])

set_option maxHeartbeats 1200000 in
lemma cutoff_mem (p : Band) : ⌊p.X⌋₊ ∈ p.I := by
  have hx := p.x
  have hf := Nat.floor_le (by linarith : 0 ≤ p.X)
  have hc := Nat.lt_floor_add_one p.X
  rw [Band.I,p.hI,mem_filter,mem_Icc]
  have h₁ : (1:ℝ) ≤ ⌊p.X⌋₊ := by linarith
  have h₂ : (⌊p.X⌋₊:ℝ) ≤ p.N := by linarith [p.hX]
  exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,by linarith [p.heX],by linarith [p.heX]⟩

set_option maxHeartbeats 1200000 in
lemma taper_size {j : ℕ} (hj : j ∈ p.I) :
    |tap p j-1| + (∑ k ∈ Ico p.a j, |(tap p k-1)-(tap p (k+1)-1)|) ≤ 6*p.η := by
  have hn := p.pos
  have hu := mem_Icc.mp hj
  have hf (i : ℕ) (hi : i ∈ Ico p.a j) :
      |(tap p i-1)-(tap p (i+1)-1)| ≤ 4/p.N := by
    rw [sub_sub_sub_cancel_right]
    unfold tap
    refine (sinc_lip _ _).trans ?_
    rw [mul_div_right_comm,mul_div_right_comm π,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)).trans
      (u_diff (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hu.2⟩))
  have hb : |tap p j-1| ≤ 2*p.η := by
    have h := sinc_lip (π*u p j/p.L) 0
    rw [sinc_zero,sub_zero,mul_div_right_comm,abs_mul] at h
    unfold tap
    rw [mul_div_right_comm]
    exact h.trans ((mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)).trans (u_bd hj))
  refine (add_le_add hb (sum_le_card_nsmul _ _ _ hf)).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hu.1]
  have hw : (j:ℝ)-p.a ≤ p.N*p.η := by
    linarith [p.width,show (j:ℝ) ≤ p.b by exact_mod_cast hu.2]
  have h := mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 4/p.N)
  rw [show p.N*p.η*(4/p.N:ℝ) = 4*p.η by field_simp] at h
  linarith

def halfInt (p : Band) := ∫ t in (p.a:ℝ)..(⌊p.X⌋₊:ℝ), f_c p.Γ p.X t

set_option maxHeartbeats 1200000 in
lemma half_approx (zc : znZ) (rh : RiemannHypothesis) (ha : 100 ≤ p.A) :
    ‖H p-halfInt p‖ ≤ 6*p.η*(9*√p.N*log p.N^2) + 5*√p.N := by
  let b := ⌊p.X⌋₊
  have hb : b ∈ p.I := cutoff_mem p
  have he : H p = ∑ n ∈ Icc p.a b, φ p n := by
    rw [H,← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    rw [mem_filter,Band.I,mem_Icc,mem_Icc,← Nat.le_floor_iff (by linarith [p.x] : 0 ≤ p.X)]
    have := (mem_Icc.mp hb).2
    unfold b at *
    omega
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Icc p.a b, f_c p.Γ p.X n) _).trans
    (add_le_add ?_ (prefix_approx p hb))
  rw [← sum_sub_distrib]
  have hdiff (n : ℕ) : φ p n - f_c p.Γ p.X n =
      ((tap p n-1:ℝ):ℂ)*f_c p.Γ p.X n := by
    change ((tap p n:ℂ) * f_c p.Γ p.X n) - _ = _
    push_cast
    ring
  simp_rw [hdiff]
  have hc : 0 ≤ 9*√p.N*log p.N^2 := by positivity
  exact (sn13AbelVar (mem_Icc.mp hb).1 (fun n => tap p n - 1)
    (fun n => f_c p.Γ p.X n) hc (fun j hj hk => prefix_bound zc rh ha
      (mem_Icc.mpr ⟨hj,hk.trans (mem_Icc.mp hb).2⟩))).trans
        (mul_le_mul_of_nonneg_right (taper_size hb) hc)
end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory TriangleLogSavingN04cV2
open Complex (I)

set_option maxHeartbeats 1400000 in
lemma end_sum (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ} {A B v : ℝ} {N : ℕ}
    (ha : 100 ≤ A) (hab : A ≤ B) (hb : B ≤ N) (hl : 10000000 ≤ log N)
    (hv : 1 ≤ |v| * A) (hv' : |v| ≤ 0.000001)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖∑ y ∈ Γ, (znM y:ℂ)*(wave v y/(y:ℂ))‖ ≤ 0.0001 * log N^2 := by
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  have hl0 : 0 < log N := by linarith
  have ht {t : ℝ} (h : t ∈ Set.uIcc A B) : 0 < t := by
    rw [Set.uIcc_of_le hab] at h
    exact ha0.trans_le h.1
  let g (t : ℝ) := wave v t / (t:ℂ)
  let g' (t : ℝ) := (freq v * wave v t)/(t:ℂ) - wave v t/(t:ℂ)^2
  have hc (t : ℝ) (h : t ∈ Set.uIcc A B) : (t:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ht h).ne'
  have hg (t : ℝ) (h : t ∈ Set.uIcc A B) : HasDerivAt g (g' t) t := by
    refine ((wave_der v t).div ((hasDerivAt_id' t).ofReal_comp) (hc t h)).congr_deriv ?_
    unfold g'
    rw [Complex.ofReal_one]
    field_simp [hc t h]
    <;> ring
  have hg' : ContinuousOn g' (Set.uIcc A B) := by
    have h₁ : Continuous (wave v) := by unfold wave; fun_prop
    exact ((continuousOn_const.mul h₁.continuousOn).div Complex.continuous_ofReal.continuousOn hc).sub
      (h₁.continuousOn.div (Complex.continuous_ofReal.pow 2).continuousOn
        (fun t h => pow_ne_zero 2 (hc t h)))
  have habel := abel_sum_eq ha0 hab
    (fun y hy => ⟨((hΓ y).mp hy).1,((hΓ y).mp hy).2.1⟩) hg hg'
  have herr := errE_bound Z rh (by linarith : 3 ≤ A) hb hΓ
  have hbd : ‖(errE Γ A B:ℂ)*g B‖ ≤ 30*log N := by
    unfold g
    rw [norm_mul,norm_div,wave_norm,Complex.norm_real,Complex.norm_real,
      norm_eq_abs,norm_eq_abs,abs_of_pos hb0]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hb0).mpr (by linarith))).trans
      (herr B ⟨hab,le_rfl⟩)
  let D (t : ℝ) := 30*log N*(|v| /t+1/t^2)
  have hD : ContinuousOn D (Set.uIcc A B) :=
    continuousOn_const.mul ((continuousOn_const.div continuousOn_id (fun _ h => (ht h).ne')).add
      (continuousOn_const.div (continuousOn_pow 2) (fun _ h => pow_ne_zero 2 (ht h).ne')))
  have cost : ‖∫ t in A..B, (errE Γ A t:ℂ)*g' t‖ ≤ ∫ t in A..B, D t := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ ?_) hD.intervalIntegrable
    intro t h
    have ht' := ha0.trans h.1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul (herr t ⟨h.1.le,h.2⟩) ((norm_sub_le _ _).trans ?_)
      (norm_nonneg _) (by positivity)
    rw [norm_div,norm_div,norm_mul,freq_norm,wave_norm,mul_one,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht']
  have hprim (t : ℝ) (h : t ∈ Set.uIcc A B) :
      HasDerivAt (fun t => 30*log N*(|v| *log t - t⁻¹)) (D t) t := by
    have hn := (ht h).ne'
    refine ((((hasDerivAt_log hn).const_mul |v|).sub (hasDerivAt_inv hn)).const_mul _).congr_deriv ?_
    unfold D
    simp only [sub_neg_eq_add,one_mul,div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hD.intervalIntegrable] at cost
  have hcost : ‖∫ t in A..B, (errE Γ A t:ℂ)*g' t‖ ≤
      30*log N*(0.000001*log N+1) := by
    refine cost.trans ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := mul_le_mul hv' (log_le_log hb0 hb)
      (log_nonneg (by linarith : 1 ≤ B)) (by norm_num)
    have h₂ := mul_nonneg (abs_nonneg v) (log_nonneg (by linarith : 1 ≤ A))
    linarith [inv_nonneg.mpr hb0.le,inv_le_one_of_one_le₀ (by linarith : 1 ≤ A)]
  have hmain := oscillatory_integral ha hab hb hv
  change ‖∫ t in A..B, g t*(znD t:ℂ)‖ ≤ 2*log N at hmain
  change ‖∑ y ∈ Γ, (znM y:ℂ)*g y‖ ≤ _
  refine (norm_le_norm_sub_add _ (∫ t in A..B, g t*(znD t:ℂ))).trans ?_
  rw [habel]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hbd hcost)) hmain).trans ?_
  nlinarith only [hl,mul_le_mul_of_nonneg_right hl hl0.le]

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory ND5 NC5 TriangleLogSavingN04cV2
open Complex (I)

def rho (y : ℝ) : ℂ := 1/2 + (y:ℂ)*I

def edge (Γ : Finset ℝ) (v : ℝ) :=
  ∑ y ∈ Γ, (znM y:ℂ)*(wave v y/rho y)

-- Integrate each term using the verified primitive from N04cV2.Sec3.
set_option maxHeartbeats 1300000 in
lemma primitive {Γ : Finset ℝ} {A B X a b : ℝ} (ha : 100 ≤ A) (hX : 0 < X)
    (ha0 : 0 < a) (hab' : a ≤ b)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    (∫ v in a..b, f_c Γ X v) =
      ((√a:ℝ):ℂ)*edge Γ (log (a/X)) - ((√b:ℝ):ℂ)*edge Γ (log (b/X)) := by
  have hfc_cont (y : ℝ) : ContinuousOn (fc_term X y) (Set.uIcc a b) := by
    have hlog : ContinuousOn (fun v : ℝ => Real.log (v / X)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab']
      exact (continuousOn_id (s := Set.Icc a b)).div_const X |>.log fun v hv =>
        div_ne_zero (ha0.trans_le hv.1).ne' hX.ne'
    refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog))))
    rw [Set.uIcc_of_le hab']
    exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn).inv₀ fun v hv => by
      dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha0.trans_le hv.1)).ne').neg
  have heq : ∫ v in a..b, f_c Γ X v =
      ∑ y ∈ Γ, (znM y : ℂ) *
        (-(((Real.sqrt b : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
          (-(((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))) := by
    have hsum_eq : (fun v => f_c Γ X v) = fun v => ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y v := by
      ext v; exact fc_eq_sum Γ X v
    rw [hsum_eq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hy0 : 0 < y := (by linarith : (0 : ℝ) < A).trans ((hΓ y).mp hy).1
      simpa [neg_mul, neg_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
        (fun v hv => by
          rw [Set.uIcc_of_le hab'] at hv
          exact hasDerivAt_fc_anti hX (ha0.trans_le hv.1) hy0) (hfc_cont y).intervalIntegrable
    · exact fun y _ => (continuousOn_const.mul (hfc_cont y)).intervalIntegrable
  rw [heq,edge,edge,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by unfold wave rho; ring

set_option maxHeartbeats 1300000 in
lemma rho_lower (y : ℝ) : y ≤ ‖rho y‖ :=
  (le_abs_self y).trans (by simpa [rho] using Complex.abs_im_le_norm (rho y))

set_option maxHeartbeats 1300000 in
lemma edge_norm {Γ : Finset ℝ} (hp : ∀ y ∈ Γ, 0 < y) (v : ℝ) :
    ‖edge Γ v‖ ≤ ∑ y ∈ Γ, (znM y:ℝ)/y := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  rw [norm_mul,Complex.norm_natCast,norm_div,wave_norm,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (hp _ hy) (rho_lower _)

set_option maxHeartbeats 1300000 in
lemma edge_err {Γ : Finset ℝ} (hp : ∀ y ∈ Γ, 100 ≤ y) (v : ℝ) :
    ‖edge Γ v - (-I)*(∑ y ∈ Γ, (znM y:ℂ)*(wave v y/(y:ℂ)))‖ ≤
      0.005*(∑ y ∈ Γ, (znM y:ℝ)/y) := by
  rw [edge,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  have h := hp y hy
  have hy0 : 0 < y := by linarith
  have hρ := rho_lower y
  have hn := norm_pos_iff.mp (hy0.trans_le hρ)
  have h₁ : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have he : (znM y:ℂ)*(wave v y/rho y) - (-I)*((znM y:ℂ)*(wave v y/(y:ℂ))) =
      ((I/2)/rho y)*((znM y:ℂ)/y)*wave v y := by
    field_simp
    unfold rho
    ring_nf
    simp [Complex.I_sq]
    <;> ring
  rw [he,norm_mul,norm_mul,norm_div,norm_div,norm_div,wave_norm,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy0,Complex.norm_I,Complex.norm_ofNat,mul_one]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (hy0.trans_le hρ)).mpr ?_) (by positivity)
  linarith

set_option maxHeartbeats 1300000 in
lemma interval_data (p : Band) (he : 2 ≤ p.η*p.X)
    (hη : 2 ≤ p.η*p.A) (ha : p.a = ⌈p.X*(1-p.η)⌉₊) :
    1 ≤ |u p p.a| * p.A ∧ |u p p.a| ≤ 2*p.η := by
  have hx : 0 < p.X := by linarith [p.x]
  have hl : p.a ∈ p.I := mem_Icc.mpr ⟨le_rfl,p.hab⟩
  have hp := p.npos hl
  have h₁ : (p.a:ℝ) ≤ p.X*(1-p.η)+1 := by
    rw [ha]
    exact (Nat.ceil_lt_add_one (by have := p.he1; exact mul_nonneg hx.le (by linarith))).le
  have h₂ := log_le_sub_one_of_pos (div_pos hp hx)
  have h₃ : (p.a:ℝ)/p.X ≤ 1-p.η/2 := (div_le_iff₀ hx).mpr (by linarith)
  have h₄ : p.η/2 ≤ |u p p.a| := by unfold u; linarith [neg_le_abs (log (p.a/p.X))]
  exact ⟨le_trans (by linarith : 1 ≤ p.η/2*p.A)
    (mul_le_mul_of_nonneg_right h₄ (by linarith [p.hA])),u_bd hl⟩

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset MeasureTheory ND5 NC5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band}

set_option maxHeartbeats 1150000 in
lemma half_estimate (zc : znZ) (rh : RiemannHypothesis)
    (ha : 100 ≤ p.A) (ha' : p.a = ⌈p.X*(1-p.η)⌉₊)
    (hl : 10000000 ≤ log p.N) (hlA : 0.249*log p.N ≤ log (p.A/(2*π)))
    (he : 2 ≤ p.η*p.X) (hη : 2 ≤ p.η*p.A) (hη' : p.η ≤ 0.0000001) :
    ‖H p‖ ≤ 0.016*√p.X*log p.N^2 := by
  have hn := p.pos
  have hx : 0 < p.X := by linarith [p.x]
  have hq := sqrt_pos.mpr hx
  have hB : log (p.B/(2*π)) ≤ log p.N/2 := by
    rw [← log_sqrt hn.le]
    have hb : 0 < p.B := by linarith [p.hAB]
    exact log_le_log (by positivity) ((div_le_self hb.le (by linarith [pi_gt_three])).trans p.hB)
  have hrec := sharp_reciprocal zc rh hl hlA hB ha p.hAB (b_le_n p) p.hg
  have hp (y : ℝ) (hy : y ∈ p.Γ) : 100 ≤ y := ha.trans ((p.hg y).mp hy).1.le
  obtain ⟨hv,hv'⟩ := interval_data p he hη ha'
  have hos := end_sum zc rh ha p.hAB (b_le_n p) hl hv (by linarith) p.hg
  have hleft : ‖edge p.Γ (u p p.a)‖ ≤ 0.0002 * log p.N^2 := by
    refine (norm_le_norm_sub_add _ ((-I)*(∑ y ∈ p.Γ, (znM y:ℂ)*
        (wave (u p p.a) y/(y:ℂ))))).trans ((add_le_add
      (edge_err hp (u p p.a)) le_rfl).trans ?_)
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
    linarith only [hos,hrec,sq_nonneg (log p.N)]
  have hright (v : ℝ) : ‖edge p.Γ v‖ ≤ 0.0151*log p.N^2 :=
    (edge_norm (fun y hy => by linarith [hp y hy]) v).trans hrec
  have ha₀ := p.npos (n:=p.a) (mem_Icc.mpr ⟨le_rfl,p.hab⟩)
  have hab : (p.a:ℝ) ≤ ⌊p.X⌋₊ := by exact_mod_cast (mem_Icc.mp (cutoff_mem p)).1
  have hb₁ := Nat.floor_le hx.le
  have hi : ‖halfInt p‖ ≤ 0.0153*√p.X*log p.N^2 := by
    rw [halfInt, primitive ha hx ha₀ hab p.hg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add
      (mul_le_mul (sqrt_le_sqrt (hab.trans hb₁)) hleft (norm_nonneg _) hq.le)
      (mul_le_mul (sqrt_le_sqrt hb₁) (hright _) (norm_nonneg _) hq.le)).trans_eq (by ring)
  have hs : √p.N ≤ 2*√p.X :=
    sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hx.le];linarith [p.hX]⟩
  have hl' : 1000000 ≤ log p.N^2 := by nlinarith
  have hcost : 6*p.η*(9*√p.N*log p.N^2)+5*√p.N ≤ 0.0007*√p.X*log p.N^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg (log p.N))
    have h₂ := mul_le_mul_of_nonneg_right hη' (by positivity : 0 ≤ √p.N*log p.N^2)
    have h₃ := mul_le_mul_of_nonneg_left hl' hq.le
    linarith only [h₁,h₂,h₃,hs,hq]
  exact (norm_le_norm_sub_add _ (halfInt p)).trans
    ((add_le_add ((half_approx zc rh ha).trans hcost) hi).trans_eq (by ring))

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset ND5 TriangleLogSavingN04cV2
variable {p : Band}

/- The first ordinate which would overflow the block cannot lie beyond twice B. -/
set_option maxHeartbeats 1250000 in
lemma next_le (zc : znZ) (rh : RiemannHypothesis)
    (ha : 100*log p.N ≤ p.A) {d : ℝ}
    (hgap : ∀ y : ℝ, p.B < y → y < d → znM y = 0) : d ≤ 2*p.B := by
  have h₁ := p.hA.trans p.hAB
  have h₂ : 0 < p.B := by linarith
  have hl := p.hLA.trans (log_le_log (by linarith [p.hA]) p.hAB)
  have hn : 2*p.B ≤ p.N := by
    nlinarith [sq_sqrt p.pos.le, sq_nonneg (√p.N-2),p.hB,p.nlarge]
  by_contra! h
  have hb : p.B ≤ 2*p.B := by linarith
  have he := znDisc zc rh (by linarith : 3 ≤ p.B) hb ∅ (by
    intro y h₁ h₂
    simp [hgap y h₁ (h₂.trans_lt h)])
  simp only [znCnt, znJ, filter_empty, sum_empty] at he
  linarith only [(abs_le.mp he).1, (ynMain h₁ hb hl).1, log_le_log h₂ hb,
    log_le_log (by positivity) hn, ha,p.hAB,p.logs]

set_option maxHeartbeats 1250000 in
lemma prefix_lower (zc : znZ) (rh : RiemannHypothesis)
    (ha : 100*log p.N ≤ p.A)
    (hnext : ∃ d : ℝ, p.B < d ∧ 0 < znM d ∧ (∀ y : ℝ, p.B < y → y < d → znM y = 0) ∧
      ⌊√(p.X*(1-p.η))/4⌋₊ < (∑ y ∈ p.Γ, znM y) + znM d) :
    √p.N ≤ 24*p.B*log p.N := by
  classical
  obtain ⟨d,hd,hm,hgap,hc⟩ := hnext
  have h₂ := next_le zc rh ha hgap
  have ha₀ : 0 < p.A := by linarith [p.hA]
  have hb₀ := ha₀.trans_le p.hAB
  have had := p.hAB.trans hd.le
  have hd₀ := hb₀.trans hd
  have hdN : d ≤ p.N := by
    nlinarith [sq_sqrt p.pos.le, sq_nonneg (√p.N-2),p.hB,p.nlarge]
  have hf (y : ℝ) (hy : p.A < y) (hd' : y ≤ d) : y ∈ insert d p.Γ ↔ 0 < znM y := by
    rw [mem_insert, p.hg]
    rcases hd'.eq_or_lt with rfl | hlt
    · simp [hm]
    by_cases hb : y ≤ p.B
    · change _ ∨ _ ∧ _ ∧ 0 < znM y ↔ _
      simp [hlt.ne,hy,hb]
    · have hz := hgap y (lt_of_not_ge hb) hlt
      simp [hlt.ne,hb,hz]
  have hr := znDisc zc rh (by linarith [p.hA] : 3 ≤ p.A) had (insert d p.Γ) hf
  have hj : znJ (insert d p.Γ) p.A d = insert d p.Γ := by
    apply filter_true_of_mem
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨p.hAB.trans_lt hd, le_rfl⟩
    · exact ⟨((p.hg y).mp hy).1, ((p.hg y).mp hy).2.1.trans hd.le⟩
  have hdn : d ∉ p.Γ := fun h => hd.not_ge ((p.hg d).mp h).2.1
  have hl : √(p.X*(1-p.η))/4 ≤ znCnt (insert d p.Γ) p.A d := by
    rw [znCnt,hj,sum_insert hdn,add_comm]
    refine (Nat.lt_floor_add_one _).le.trans ?_
    exact_mod_cast (Nat.succ_le_of_lt hc)
  have hx : √p.N ≤ 2*√(p.X*(1-p.η)) := by
    have hx₀ : p.X/2 ≤ p.X*(1-p.η) := by nlinarith [p.x,p.he1]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by linarith [p.x])]
    linarith [p.hX]
  have hm₁ : (d-p.A)*log d ≤ 2*p.B*log p.N :=
    mul_le_mul_of_nonneg_left (log_le_log hd₀ hdN) (sub_nonneg.mpr had) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith [p.logs]))
  have hm₂ : log p.N ≤ p.B*log p.N := by
    exact le_mul_of_one_le_left (by linarith [p.logs]) (by linarith [p.hA,p.hAB])
  linarith only [hl,hx,(abs_le.mp hr).2,(ynMain p.hA had p.hLA).2,hm₁,hm₂,
    log_le_log ha₀ had,log_le_log hd₀ hdN,p.logs,p.hAB,p.hA,
    mul_le_mul_of_nonneg_right (p.hA.trans p.hAB) (by linarith [p.logs] : 0 ≤ log p.N)]

set_option maxHeartbeats 1250000 in
lemma log_endpoints (hl : 10000000 ≤ log p.N) (hA : p.A = (p.N:ℝ)^(1/4:ℝ))
    (hp : √p.N ≤ 24*p.B*log p.N) :
    0.249*log p.N ≤ log (p.A/(2*π)) ∧ log (p.A/(2*π)) ≤ 0.25*log p.N ∧
    0.497*log p.N ≤ log (p.B/(2*π)) := by
  have hn := p.pos
  have ha : 0 < p.A := by linarith [p.hA]
  have hb := ha.trans_le p.hAB
  have hl₀ : 0 < log p.N := by linarith
  have hm := log_le_log (by positivity) hp
  rw [log_sqrt hn.le,log_mul (by positivity) hl₀.ne',log_mul (by norm_num) hb.ne'] at hm
  have hs := log_le_sub_one_of_pos (by positivity : 0 < log p.N/2000)
  rw [log_div hl₀.ne' (by norm_num)] at hs
  have ha' : log p.A = log p.N/4 := by rw [hA,log_rpow hn]; ring
  rw [log_div ha.ne' (by positivity), log_div hb.ne' (by positivity)]
  have hπ := log_le_sub_one_of_pos (by positivity : 0 < 2*π)
  have hπ' := log_nonneg (by linarith [pi_gt_three] : 1 ≤ 2*π)
  refine ⟨by linarith [pi_lt_d2],by linarith,?_⟩
  linarith [pi_lt_d2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]

set_option maxHeartbeats 1250000 in
lemma main_lower (hl : 10000000 ≤ log p.N)
    (hu : log (p.A/(2*π)) ≤ 0.25*log p.N)
    (hv : 0.497*log p.N ≤ log (p.B/(2*π))) :
    0.0028*p.N*log p.N^3 ≤
      (p.N:ℝ)*(log (p.B/(2*π))^3-log (p.A/(2*π))^3)/(6*π)/2 := by
  have hn := p.pos
  have hl₀ : 0 < log p.N := by linarith
  have ha : 0 ≤ log (p.A/(2*π)) := log_nonneg
    ((le_div_iff₀ (by positivity)).mpr (by linarith [p.hA,pi_lt_d2]))
  rw [div_div,le_div_iff₀ (by positivity)]
  have h₁ := sub_le_sub (pow_le_pow_left₀ (by positivity) hv 3) (pow_le_pow_left₀ ha hu 3)
  have h₂ := mul_le_mul_of_nonneg_left pi_lt_d2.le (by positivity : 0 ≤ (p.N:ℝ)*log p.N^3)
  linarith only [mul_le_mul_of_nonneg_left h₁ hn.le,h₂,
    show 0 ≤ (p.N:ℝ)*log p.N^3 by positivity]

end
end BZ03

namespace BZ03
noncomputable section
open Real Finset Filter ND5 NC5 TriangleLogSavingN04cV2 AnalyticNumberTheory.RiemannZeta
variable {p : Band}

set_option maxHeartbeats 1400000 in
lemma big_conditions (K D c : ℝ) :
    ∀ᶠ N : ℕ in atTop, 10000000 ≤ log N ∧ c ≤ log N ∧
      2*(2*K+14400*D)+10*K/4 ≤ 0.001*log N ∧
      2 ≤ (N:ℝ)^(-1/10:ℝ)*(N:ℝ)^(1/4:ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have he : Tendsto (fun N : ℕ => (N:ℝ)^((-1/10:ℝ)+1/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < -1/10 + 1/4)).comp hn
  filter_upwards [hl.eventually_ge_atTop 10000000,hl.eventually_ge_atTop c,
    hl.eventually_ge_atTop ((2*(2*K+14400*D)+10*K/4)/0.001),
    he.eventually_ge_atTop 2,eventually_ge_atTop 1] with N ha hb hc hd hN
  refine ⟨ha,hb,(div_le_iff₀' (by norm_num : (0:ℝ) < 0.001)).mp hc,?_⟩
  rw [← Real.rpow_add (by positivity : (0:ℝ) < N)]
  exact hd

set_option maxHeartbeats 1400000 in
lemma scale_bounds (hl : 10000000 ≤ log p.N)
    (hA : p.A = (p.N:ℝ)^(1/4:ℝ)) (he : 2 ≤ p.η*p.A)
    (hm : p.η*log p.N^12 ≤ 1) (ht : log p.N^24 ≤ √p.N) :
    100*log p.N ≤ p.A ∧ 2 ≤ p.η*p.X ∧ p.η ≤ 0.0000001 ∧
    2*window p ≤ p.η ∧ log p.N ≤ 2/window p ∧ 2/window p ≤ √p.N := by
  have hn := p.pos
  have hp := sqrt_pos.mpr hn
  have h₁ : 1 ≤ log p.N := by linarith
  have hs : p.A^2 = √p.N := by
    rw [hA,← Real.rpow_mul_natCast hn.le,Real.sqrt_eq_rpow]
    norm_num
  have hx : p.A ≤ p.X := by
    nlinarith [p.hAB,p.hB,sq_sqrt hn.le,p.hX,p.nlarge,sq_nonneg (√p.N-2)]
  have hr : log p.N^12 ≤ p.A := by
    have hr : (log p.N^12)^2 ≤ p.A^2 := by rw [← pow_mul, hs];exact ht
    exact le_of_sq_le_sq hr (by linarith [p.hA])
  have h₂ := pow_le_pow_right₀ h₁ (by decide : 2 ≤ 12)
  have h₃ : 10000000 ≤ log p.N^12 := by nlinarith only [hl,h₂]
  have h₄ : log p.N * log p.N^12 ≤ √p.N := by
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h₁ (by decide : 12+1 ≤ 24)).trans ht
  refine ⟨by nlinarith only [h₂,hr,hl],he.trans (mul_le_mul_of_nonneg_left hx p.he.le),
    by linarith only [hm,mul_le_mul_of_nonneg_left h₃ p.he.le],?_,?_,?_⟩
  · rw [window,← mul_div_assoc,div_le_iff₀ hp,← hs]
    linarith only [hr,mul_le_mul_of_nonneg_right he (by linarith [p.hA] : 0 ≤ p.A)]
  · rw [le_div_iff₀ (window_pos p),window,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [h₄,hp]
  · rw [div_le_iff₀ (window_pos p),window,mul_div_cancel₀ _ hp.ne']
    linarith

set_option maxHeartbeats 1400000 in
lemma single_bound {K C : ℝ} (zc : znZ) (rh : RiemannHypothesis)
    (hk : 0 < K) (hs : Sieve p.N K) (hc : 0 < C) (ht : sn13SN10Hyp C)
    (h1 : log p.N^24 ≤ √p.N) (h2 : p.η*log p.N^12 ≤ 1)
    (h3 : (step p.N ^ 49)^2 ≤ √p.N) (h4 : 4 ≤ step p.N)
    (he : penalty K C ≤ 0.00001*√(log p.N))
    (hp : ‖P p‖ ≤ 0.171*√p.X*log p.N) (hh : ‖H p‖ ≤ 0.016*√p.X*log p.N^2) :
    (2*single p (φ p) (φ p)).im + 0.00001*p.N*log p.N^3 ≤ 0.0028*p.N*log p.N^3 := by
  have hl : 0 < log p.N := by linarith [p.logs]
  have hx : 0 < p.X := by linarith [p.x]
  have hn := p.pos
  have he' : ‖single p (φ p) (φ p) - P p*H p‖ ≤ 0.00001*p.N*log p.N^3 := by
    refine (approx zc rh hk hs hc ht h1 h2 h3 h4).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he hn.le) (sq_nonneg _)) (sqrt_nonneg _)).trans_eq ?_
    linear_combination (0.00001*(p.N:ℝ)*log p.N^2) * sq_sqrt hl.le
  have hph : ‖P p*H p‖ ≤ 0.001368*p.N*log p.N^3 := by
    rw [norm_mul]
    refine (mul_le_mul hp hh (norm_nonneg _) (by positivity)).trans_eq ?_
    linear_combination (0.002736*log p.N^3) * sq_sqrt hx.le +
      (0.002736*log p.N^3) * p.hX
  have hn₁ := (norm_le_norm_sub_add (single p (φ p) (φ p)) (P p*H p)).trans
    (add_le_add he' hph)
  have hn₂ := Complex.im_le_norm (2*single p (φ p) (φ p))
  rw [norm_mul,Complex.norm_ofNat] at hn₂
  linarith only [hn₁,hn₂,show 0 ≤ (p.N:ℝ)*log p.N^3 by positivity]

end
end BZ03

open Filter Real Finset MeasureTheory ND5 BZ03 TriangleLogSavingN04cV2
set_option maxHeartbeats 2300000 in

theorem Conjectures.TriangleLogSaving.Bz03 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let Z : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*e (y*Real.log u)
let f : ℕ → ℂ := fun a => -Z ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let sinc : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u/u
let φ : ℕ → ℂ := fun a => (sinc (Real.pi*Real.log ((a:ℝ)/X)/L):ℂ)*f a
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
let z : ℕ → ℂ := fun a => ((ArithmeticFunction.vonMangoldt a - 1:ℝ):ℂ)
let D := (N:ℝ)*(Real.log (B/(2*Real.pi))^3-Real.log (A/(2*Real.pi))^3)/(6*Real.pi)
let E := 2*T (fun a b => z a*φ a*φ b)
E.im + δ*(N:ℝ)*(Real.log N)^3 ≤ D/2) := by
  intro rh ρ mult full takeBlock e
  have zc : sn13ZnZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C9,hC9,t9⟩ := NC5Source.SN9RH rh
  obtain ⟨C,hC,t10⟩ := Conjectures.TriangleLogSaving.SN10 ⟨C9,hC9,t9⟩
  have ht : sn13SN10Hyp C := by
    intro X t a b hX ha hab hb ht
    exact (t10 X t t a b hX ⟨ha,hab,hb,ht⟩ ⟨ha,hab,hb,ht⟩).1
  obtain ⟨K,hK,hs⟩ := sieve_exists
  obtain ⟨D₀,hD₀,hDtest⟩ := NC5.plain_test rh
  obtain ⟨Zenum,_⟩ := AnalyticNumberTheory.RiemannZeta.exists_centered_logDeriv_riemannZeta
  refine ⟨0.00001,by norm_num,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((((large.and hs).and
    (smaller (NC5.penalty K C) 0.00001 (by norm_num))).and NC5.growth).and
    (big_conditions K D₀ (smallMass Zenum)))
  obtain ⟨N₁,h100,hh⟩ := Conjectures.TriangleLogSaving.SN1V2 rh
  refine ⟨max N₀ N₁, le_trans h100 (le_max_right _ _), ?_⟩
  intro N hN X L A x₀ cap
  obtain ⟨⟨⟨⟨⟨h200,ha12,hla,hc,hx,hl4,hlog,he1,hex,he12,h24⟩,hsN⟩,heps⟩,⟨ha100,h4,h3⟩⟩,⟨hb₁,hb₂,hb₃,hb₄⟩⟩ := hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨B,⟨Γ,hg,hB,hm,hnext⟩,_⟩ := (hh N ((le_max_right _ _).trans hN)).1
  refine ⟨B,Γ,⟨hg,hB,hm,hnext⟩,?_⟩
  intro Z f sinc φ I T z D E
  have ha : 10 ≤ A := le_trans (by norm_num : (10:ℝ) ≤ 12) ha12
  let η := (N:ℝ)^(-1/10:ℝ)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := he1
  have hX : X = (N:ℝ)/2 := rfl
  have hx' : 4 ≤ X := hx
  have hx0 : x₀ = X*(1-η) := rfl
  have hAB : A ≤ B := ((hg B).mp hB).1.1.le
  have hg' : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y := by
    intro y
    rw [hg y]
    exact and_assoc
  have hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ √N/4 := by
    have h1 : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have h3 : √x₀ ≤ √N := sqrt_le_sqrt (by rw [hx0]; nlinarith only [hX,hx',he])
    linarith only [h1,h2,h3]
  have hb := sn13YnCap zc rh Γ ha hla hAB hg' hcap hc
  obtain ⟨_,hab,_,hi,ha₀,hb₀⟩ :=
    span_eq (show (N:ℝ) = 2*X by rw [hX]; ring) hx' he he' hex
  let p : Band := ⟨N,X,L,η,A,B,Γ,⌈X*(1-η)⌉₊,⌊X*(1+η)⌋₊,h200,hX,rfl,hl4,he,he',hex,
    ha,hla,hAB,hb,hg',hcap,hab,ha₀,hb₀,hi.symm⟩
  have hl : 10000000 ≤ log p.N := hb₁
  have hm' : (∑ y ∈ p.Γ, (znM y:ℝ)) ≤ √p.X/4 := by
    have h1 : ((∑ y ∈ Γ, znM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have hsx : √x₀ ≤ √X := sqrt_le_sqrt (by rw [hx0]; nlinarith only [hx',he])
    change (∑ y ∈ Γ, (znM y:ℝ)) ≤ √X/4
    rw [← Nat.cast_sum]
    linarith only [h1,h2,hsx]
  obtain ⟨hLa,hXe,hη',hw,hw₁,hw₂⟩ := scale_bounds (p:=p) hl rfl hb₄ he12 h24
  have hprefix := prefix_lower (p:=p) zc rh hLa hnext
  obtain ⟨hA₁,hA₂,hB₁⟩ := log_endpoints (p:=p) hl rfl hprefix
  have hP : ‖NC5.P p‖ ≤ 0.171*√p.X*log p.N := by
    refine (center_estimate (p:=p) zc rh Zenum hK hsN (by linarith only [hl])
      hw (le_trans (by linarith only [hl] : 1000 ≤ log p.N) hw₁)
      (le_trans hb₂ hw₁) hw₂ h24 he12 hD₀ (hDtest p) hm').trans ?_
    have hx₁ : 0 < p.X := by linarith [p.x]
    have hs : √p.N ≤ 2*√p.X :=
      sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hx₁.le]; linarith [p.hX]⟩
    have hδ : 2*(2*K+14400*D₀)+10*K/4 ≤ 0.001*log p.N := hb₃
    linarith only [mul_le_mul_of_nonneg_right hδ (sqrt_nonneg p.X),
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*K+14400*D₀)]
  have hH := half_estimate (p:=p) zc rh ha100 rfl hl hA₁ hXe hb₄ hη'
  have eq : T (fun n m => z n*φ n*φ m) = NC5.single p (ND5.φ p) (ND5.φ p) := NC5.to_single p
  have hr := (single_bound (p:=p) zc rh hK hsN hC ht h24 he12 h3 h4 heps hP hH).trans
    (main_lower (p:=p) hl hA₂ hB₁)
  rw [← eq] at hr
  exact hr
