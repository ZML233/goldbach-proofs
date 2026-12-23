import Conjectures.TriangleLogSaving.Bi02.Defs

/-!
Adapted from carl-joseph-lee, Conjectures.TriangleLogSaving.P052V2,
commit ce5f3c7ce, distributed under the Apache License 2.0 (see LICENSE).
The original auxiliary lemmas are private. This version keeps the logarithmic
bound from Jensen's formula when applying Borel–Carathéodory and Cauchy's
estimate, and covers the wider strip ending at real part 4. The resulting
logarithmic derivative grows at most logarithmically with the height.
-/

namespace VariationBN04
open VariationBI
namespace StripGrowthBI
noncomputable section
open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped Classical

private def partialCount (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
private def errorKernel (A : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((A x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)
private def regular (A : ℝ → ℝ) (s : ℂ) : ℂ :=
  s + s * (s-1) * (∫ x in Ici (1:ℝ), errorKernel A s x)
private def major (θ C : ℝ) (A : ℝ → ℝ) := ∀ x : ℝ, 1 ≤ x → |A x-x| ≤ C*x^θ
private def field (θ : ℝ) := {s : ℂ | θ < s.re}

private theorem sumO {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
  refine isBigO_iff.mpr ⟨C+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := (abs_le.mp (h n hn')).2
  simp only [partialCount, Nat.floor_natCast] at p
  have hle := Real.rpow_le_rpow_of_exponent_le hn' hθ
  rw [Real.rpow_one] at hle
  rw [Real.rpow_one,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

private theorem ls_bound {f : ℕ → ℝ} (h1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r →
      1 ≤ ‖(s-1) * LSeries (fun n => (f n : ℂ)) s‖ := by
  let w := fun n => (f n : ℂ)
  have ha := LSeries.tendsto_atTop (f := w)
    (lt_of_le_of_lt (hs 2 (by norm_num)).abscissaOfAbsConv_le (by simp))
  have hl := (Complex.continuous_re.tendsto _).comp ha
  have hlt : (w 1).re < 3/2 := by simp [w,h1]; norm_num
  filter_upwards [hl.eventually (gt_mem_nhds hlt), eventually_ge_atTop (3:ℝ)] with r hr h3
  intro s sr
  have he : ∀ z : ℂ, z.re = r → 1 + (∑' n : ℕ, LSeries.term w z (n+2)) = LSeries w z := by
    intro z hz
    have hs' : Summable (LSeries.term w z) := hs _ (by linarith)
    simpa [Finset.sum_range_succ, LSeries, LSeries.term, w, h1] using
      hs'.sum_add_tsum_nat_add 2
  have hsr : Summable (fun n : ℕ => LSeries.term w (r:ℂ) (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by simpa using show 1 < r by linarith))
  have hss : Summable (fun n : ℕ => LSeries.term w s (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by linarith))
  have hn (n : ℕ) : ‖LSeries.term w s (n+2)‖ = (LSeries.term w (r:ℂ) (n+2)).re := by
    rw [LSeries.norm_term_eq, sr]
    have hn : n + 2 ≠ 0 := by omega
    simp only [LSeries.term, hn, ↓reduceIte, w, Complex.norm_real, Real.norm_of_nonneg (hf _)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div,
      Complex.ofReal_re]
  change (LSeries w (r:ℂ)).re < 3/2 at hr
  rw [← he _ rfl, Complex.add_re, Complex.one_re, Complex.re_tsum hsr, ← funext hn] at hr
  have hu := norm_tsum_le_tsum_norm hss.norm
  have hw : 1/2 ≤ ‖LSeries w s‖ := by
    rw [← he _ sr]
    linarith [norm_sub_le (1 + (∑' n : ℕ, LSeries.term w s (n+2))) (∑' n : ℕ, LSeries.term w s (n+2)),
      show ‖1 + (∑' n : ℕ, LSeries.term w s (n+2)) - (∑' n : ℕ, LSeries.term w s (n+2))‖ = 1 by simp]
  have hu' : 2 ≤ ‖s - 1‖ := by
    have ht := Complex.re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re] at ht
    linarith
  rw [norm_mul]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hu' hw (by norm_num) (norm_nonneg _))

private theorem measurable_acc (f : ℕ → ℝ) : Measurable (partialCount f) :=
  (measurable_of_countable (f := fun n => ∑ k ∈ Finset.Icc 1 n, f k)).comp
    (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)

private theorem err_bound {A : ℝ → ℝ} {C θ δ : ℝ}
    (hC : 0 < C) (h : major θ C A) (_hd : θ < δ) (s : ℂ) (hs : δ ≤ s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖errorKernel A s x‖ ≤ C*x^(θ + (-δ-1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [errorKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_add hx0, ← mul_assoc]
  exact mul_le_mul (h x hx.le)
    (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith)) (by positivity) (by positivity)

private theorem growth {A : ℝ → ℝ} {C θ δ : ℝ}
    (hC : 0 < C) (h : major θ C A) (hd : θ < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, δ ≤ s.re → ‖regular A s‖ ≤ M * (1 + ‖s‖)^2 := by
  let B : ℝ := ∫ x in Ioi (1:ℝ), C*x^(θ + (-δ - 1))
  have hB : IntegrableOn (fun x : ℝ => C*x^(θ + (-δ-1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
  refine ⟨1+|B|, by positivity, ?_⟩
  intro s hs
  have hle : ‖∫ x in Ioi (1:ℝ), errorKernel A s x‖ ≤ |B| :=
    (norm_integral_le_of_norm_le hB (err_bound hC h hd s hs)).trans (le_abs_self _)
  rw [regular, integral_Ici_eq_integral_Ioi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h1 : ‖s-1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
  have h2 : ‖s‖ * ‖s-1‖ ≤ (1+‖s‖)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul h2 hle (norm_nonneg _) (sq_nonneg (1+‖s‖)),norm_nonneg s]

private theorem reg_L {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (s : ℂ) (hs : 1 < s.re) :
    regular (partialCount f) s = (s-1) * LSeries (fun n => (f n : ℂ)) s := by
  have hI : IntegrableOn (errorKernel (partialCount f) s) (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => C*x^(θ + (-s.re-1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    exact hi.mono' (by
      have hm := measurable_acc f
      unfold errorKernel
      fun_prop) (err_bound hC h (by linarith : θ < s.re) s le_rfl)
  have hz : (-s).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hz (by norm_num)
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1:ℝ)),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (f k : ℂ)) * (x:ℂ)^(-(s+1)) =
      errorKernel (partialCount f) s x + (x:ℂ)^(-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 1 < x := hx
    have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have ht : (x:ℂ)^(-s) = (x:ℂ)^(-s-1)*(x:ℂ) := by
      simpa [Complex.cpow_one] using Complex.cpow_add (-s-1) 1 h0
    rw [ht, errorKernel, partialCount, Complex.ofReal_sub, Complex.ofReal_sum, neg_add, ← sub_eq_add_neg]
    ring
  rw [regular, integral_Ici_eq_integral_Ioi, LSeries_eq_mul_integral_of_nonneg f
    (by norm_num : (0:ℝ) ≤ 1) hs (sumO hC hθ h hf) hf, integral_congr_ae he,
    integral_add hI hi, integral_Ioi_cpow_of_lt hz (by norm_num)]
  have hz' : -s + 1 ≠ 0 := by
    intro hz'
    have := congrArg Complex.re hz'
    simp at this
    linarith
  rw [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

private theorem large_line {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (h1 : f 1 = 1) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖regular (partialCount f) s‖ := by
  have hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s := by
    intro s ss
    apply LSeriesSummable_of_sum_norm_bigO (r := 1) _ zero_le_one ss
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hf _)] using sumO hC hθ h hf
  filter_upwards [ls_bound h1 hf hs, eventually_gt_atTop 1] with r hr hr'
  intro s sr
  rw [reg_L hC hθ h hf _ (by linarith)]
  exact hr _ sr

private theorem fieldOpen (θ : ℝ) : IsOpen (field θ) :=
  isOpen_lt continuous_const Complex.continuous_re
private theorem fieldConv (θ : ℝ) : Convex ℝ (field θ) :=
  convex_halfSpace_gt (Complex.reCLM.isLinear) θ

private theorem onesMajor : major 0 1 (partialCount fun _ => 1) := by
  intro x hx
  have ha : (partialCount (fun _ => 1) x) = (⌊x⌋₊ : ℝ) := by simp [partialCount]
  rw [ha,Real.rpow_zero,one_mul]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
    by linarith [Nat.floor_le (show 0 ≤ x by linarith)]⟩

private theorem regDiff {θ : ℝ} (hθ : 0 < θ) :
    AnalyticOnNhd ℂ (regular (partialCount fun _ => 1)) (field θ) := by
  let A := partialCount (fun _ => 1)
  let g : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => ((A x - x : ℝ) : ℂ))
  have gm : Measurable g := by
    have hA : Measurable A := measurable_acc _
    unfold g
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have gb (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [show g x = _ from indicator_of_mem hx _, Complex.norm_real, Real.norm_eq_abs]
      simpa [A] using onesMajor x (le_of_lt hx)
    · simp [g,hx]
  have gi : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1:ℝ)).mono gm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using gb x)
  have eq : regular A = fun s => s + s*(s-1)*mellin g (-s) := by
    ext1 s
    rw [regular, integral_Ici_eq_integral_Ioi,mellin]
    have he : (fun x : ℝ => (x:ℂ)^(-s-1) • g x) =
        (Ioi (1:ℝ)).indicator (errorKernel A s) := by
      ext1 x
      by_cases h : x ∈ Ioi (1:ℝ) <;> simp [g,errorKernel,h,mul_comm]
    rw [he,setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rw [show regular (partialCount fun _ => 1) = _ from eq]
  apply DifferentiableOn.analyticOnNhd _ (fieldOpen _)
  intro z hz
  change θ < z.re at hz
  have d : DifferentiableAt ℂ (mellin g) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-z).re-1)
      (gi.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by linarith)
    · exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by simpa using gb x)
    · apply IsBigO.of_bound 1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
      have h : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
      simp [g,h]
  have hi : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
  exact (hi.add ((hi.mul (hi.sub_const 1)).mul (d.comp z hi.neg))).differentiableWithinAt

private theorem identify {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hZ : AnalyticOnNhd ℂ zreg (field θ)) :
    EqOn (regular (partialCount fun _ => 1)) zreg (field θ) := by
  apply (regDiff hθ).eqOn_of_preconnected_of_eventuallyEq hZ (fieldConv θ).isPreconnected
    (show (2:ℂ) ∈ field θ by change θ < (2:ℂ).re; norm_num; linarith)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num))] with s hs
  change 1 < s.re at hs
  rw [reg_L zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) s hs]
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  simpa [zreg,hne,show (fun _ : ℕ => (1:ℂ)) = (1 : ℕ → ℂ) from rfl] using
    congrArg (fun a => (s-1)*a) (LSeries_one_eq_riemannZeta hs)

private def upper (θ Y0 : ℝ) := {s : ℂ | θ < s.re ∧ Y0 < s.im}

private theorem upperConv (θ Y0 : ℝ) : Convex ℝ (upper θ Y0) :=
  (convex_halfSpace_gt (Complex.reCLM.isLinear) θ).inter
    (convex_halfSpace_gt (Complex.imCLM.isLinear) Y0)

private theorem quotient_upper {F Z : ℂ → ℂ} {θ Y0 : ℝ} {p0 : ℂ}
    (hp0 : p0 ∈ upper θ Y0) (hz0 : Z p0 ≠ 0)
    (hF : AnalyticOnNhd ℂ F (upper θ Y0)) (hZ : AnalyticOnNhd ℂ Z (upper θ Y0))
    (ho : ∀ s ∈ upper θ Y0, analyticOrderAt F s = analyticOrderAt Z s) :
    ∃ H : ℂ → ℂ, ∀ s ∈ upper θ Y0, AnalyticAt ℂ H s ∧ H s ≠ 0 ∧ F s = H s * Z s := by
  have hnt : ∀ u : upper θ Y0, analyticOrderAt Z u ≠ ⊤ := by
    apply (hZ.exists_analyticOrderAt_ne_top_iff_forall
      ⟨⟨p0, hp0⟩, (upperConv θ Y0).isPreconnected⟩).mp
    refine ⟨⟨p0, hp0⟩, ?_⟩
    change analyticOrderAt Z p0 ≠ ⊤
    rw [(hZ _ hp0).analyticOrderAt_eq_zero.mpr hz0]
    simp
  let H := fun s : ℂ => limUnder (𝓝[≠] s) (fun z => F z / Z z)
  refine ⟨H, fun s hs => ?_⟩
  have hnat : analyticOrderAt Z s = ↑(analyticOrderAt Z s).toNat :=
    (ENat.natCast_toNat (hnt ⟨s,hs⟩)).symm
  obtain ⟨g,hg,gnz,hg'⟩ := (hZ s hs).analyticOrderAt_eq_natCast.mp hnat
  obtain ⟨f,hf,fnz,hf'⟩ := (hF s hs).analyticOrderAt_eq_natCast.mp ((ho s hs).trans hnat)
  have hl : H =ᶠ[𝓝 s] fun z => f z / g z := by
    filter_upwards [hg'.eventually_nhds, hf'.eventually_nhds,
      hf.eventually_analyticAt, hg.eventually_analyticAt, hg.continuousAt.eventually_ne gnz]
      with y hy hy' hfa hga hy0
    apply Tendsto.limUnder_eq
    apply ((hfa.continuousAt.div hga.continuousAt hy0).continuousWithinAt
      (s := {y}ᶜ)).tendsto.congr'
    have hneq : ∀ᶠ z in 𝓝[≠] y, z ≠ s := by
      by_cases hys : y = s
      · subst y; exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds hys).filter_mono nhdsWithin_le_nhds
    filter_upwards [hneq, hy.filter_mono nhdsWithin_le_nhds,
      hy'.filter_mono nhdsWithin_le_nhds] with z hzs hz hz'
    rw [hz, hz', smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hzs))]
    rfl
  refine ⟨(hf.div hg gnz).congr hl.symm, hl.eq_of_nhds ▸ ?_, ?_⟩
  · exact div_ne_zero fnz gnz
  · rw [hl.eq_of_nhds, hf'.self_of_nhds, hg'.self_of_nhds, smul_eq_mul, smul_eq_mul]
    field_simp

private theorem logarithm {H : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ z ∈ ball c r, AnalyticAt ℂ H z ∧ H z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ AnalyticOnNhd ℂ L (ball c r) ∧
      ∀ z ∈ ball c r, deriv L z = deriv H z / H z ∧ H z = H c * Complex.exp (L z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball c r) :=
    fun z hz => (((hh z hz).1.deriv.div (hh z hz).1 (hh z hz).2).differentiableAt).differentiableWithinAt
  obtain ⟨L,hl,hl'⟩ := hd.isExactOn_ball.with_val_at c 0
  let f := fun z => H z / Complex.exp (L z)
  have hf : ∀ z ∈ ball c r, HasDerivAt f 0 z := by
    intro z hz
    have h := (hh z hz).1.differentiableAt.hasDerivAt.div (hl' z hz).cexp (Complex.exp_ne_zero _)
    convert h using 1
    have h0 := (hh z hz).2
    field_simp
    ring
  have hL : DifferentiableOn ℂ L (ball c r) :=
    fun z hz => (hl' z hz).differentiableAt.differentiableWithinAt
  refine ⟨L,hl,hL.analyticOnNhd isOpen_ball,fun z hz => ⟨(hl' z hz).deriv,?_⟩⟩
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (f:=f) (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv) hz (mem_ball_self hr)
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa [f,hl] using he)

open MeromorphicOn InnerProductSpace

private theorem jensen_lower {c : ℂ} {R : ℝ} {Z : ℂ → ℂ}
    (hR : 0 < R) (hZ : AnalyticOnNhd ℂ Z (closedBall c |R|)) (hc : 1 ≤ ‖Z c‖) :
    0 ≤ Real.circleAverage (fun z => Real.log ‖Z z‖) c R := by
  have hz : Z c ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [hZ.circleAverage_log_norm hz]
  refine add_nonneg (finsum_nonneg fun u => ?_) (Real.log_nonneg hc)
  by_cases hu : u ∈ closedBall c |R|
  · by_cases he : u = c
    · subst u
      simp [AnalyticOnNhd.divisor_apply,hZ,(hZ c hu).analyticOrderAt_eq_zero.mpr hz]
    have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have hd : ‖c-u‖ ≤ R := by rwa [mem_closedBall,abs_of_pos hR,dist_eq_norm'] at hu
    exact mul_nonneg (mod_cast hZ.divisor_nonneg ..)
      (Real.log_nonneg (by rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]; exact hd))
  · simp [hu]

private theorem pk {w z c : ℂ} {R d : ℝ} (hd : 0 < d)
    (hw : ‖w-c‖ ≤ R-d) (hz : z ∈ sphere c R) :
    0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ R^2/d^2 := by
  rw [poissonKernel]
  rw [mem_sphere,dist_eq_norm] at hz
  have hh : d ≤ ‖z-c-(w-c)‖ :=
    (show d ≤ ‖z-c‖ - ‖w-c‖ by linarith).trans (norm_sub_norm_le _ _)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (by gcongr; linarith)) (sq_nonneg _)
  · rw [hz]
    exact div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity) (by gcongr)

private theorem real_est {F Z H L : ℂ → ℂ} {c z : ℂ} {M : ℝ}
    (_hm : 0 < M) (hf : ‖F z‖ ≤ M) (hc : ‖Z c‖ ≤ M)
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (he : F c = H c * Z c) (hx : F z = H z * Z z)
    (hL : H z = H c * Complex.exp (L z)) (hz : Z z ≠ 0) :
    (L z).re ≤ 2 * Real.log M - Real.log ‖Z z‖ := by
  have hf0 : F c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh0 : H c ≠ 0 := left_ne_zero_of_mul (he ▸ hf0)
  have hz0 : Z c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hfz : F z ≠ 0 := by rw [hx,hL]; exact mul_ne_zero (mul_ne_zero hh0 (Complex.exp_ne_zero _)) hz
  have ha := Real.log_le_log (norm_pos_iff.mpr hfz) hf
  have hb := Real.log_le_log (norm_pos_iff.mpr hz0) hc
  have hc' := Real.log_nonneg hfc
  rw [he,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hh0) (norm_ne_zero_iff.mpr hz0)] at hc'
  rw [hx,hL,norm_mul,norm_mul,Complex.norm_exp,Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hh0) (Real.exp_pos _).ne')
    (norm_ne_zero_iff.mpr hz), Real.log_mul (norm_ne_zero_iff.mpr hh0) (Real.exp_pos _).ne',
    Real.log_exp] at ha
  linarith

open MeromorphicOn InnerProductSpace

private theorem boundary_log {F Z H L : ℂ → ℂ} {c w : ℂ} {M R d : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hw : ‖w-c‖ ≤ R-d)
    (hZ : AnalyticOnNhd ℂ Z (closedBall c R))
    (hl : AnalyticOnNhd ℂ L (closedBall c R))
    (hf : ∀ z ∈ closedBall c R, F z = H z * Z z ∧ H z = H c * Complex.exp (L z))
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (hb : ∀ z ∈ closedBall c R, ‖F z‖ ≤ M ∧ ‖Z z‖ ≤ M) :
    (L w).re ≤ R^2/d^2 * (2 * Real.log M) := by
  let K := R^2/d^2
  let U := fun z => (L z).re
  let W := fun z => Real.log ‖Z z‖
  let A := poissonKernel c w • U + K • W
  have hmc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hm : 1 ≤ M := hfc.trans (hb c hmc).1
  have hK : 0 ≤ K := by unfold K; positivity
  have hwa : w ∈ ball c R := by rw [mem_ball,dist_eq_norm];linarith
  have hn : HarmonicOnNhd U (closedBall c R) := fun z hz => (hl z hz).harmonicAt_re
  have hz : AnalyticOnNhd ℂ Z (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hiW : CircleIntegrable W c R :=
    (hz.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hiP : CircleIntegrable (poissonKernel c w • U) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z h
    have hne : z-c-(w-c) ≠ 0 := sub_ne_zero.mpr (by
      rw [mem_sphere,dist_eq_norm] at h
      intro h'
      rw [h'] at h
      linarith)
    have hq : ContinuousAt (poissonKernel c w) z := by
      unfold poissonKernel
      have ha : ContinuousAt (fun x : ℂ => ‖x-c‖ ^ 2 - ‖w-c‖ ^ 2) z := by fun_prop
      have hb : ContinuousAt (fun x : ℂ => ‖x-c-(w-c)‖ ^ 2) z := by fun_prop
      exact ha.div hb (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
    exact (hq.smul (Complex.continuous_re.continuousAt.comp (hl z (sphere_subset_closedBall h)).continuousAt)).continuousWithinAt
  have hi : CircleIntegrable A c R := hiP.add hiW.const_smul
  let B := fun z => if Z z = 0 then 0 else A z
  have he : A =ᶠ[codiscreteWithin (sphere c |R|)] B := by
    have hgood := hz.preimage_zero_mem_codiscreteWithin
      (norm_pos_iff.mp (by linarith : 0 < ‖Z c‖)) (mem_closedBall_self (abs_nonneg _))
      ((convex_closedBall _ _).isConnected ⟨_,mem_closedBall_self (abs_nonneg _)⟩)
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hgood] with z h
    change Z z ≠ 0 at h
    simp [B,h]
  have he' : Real.circleAverage A c R ≤ K * (2 * Real.log M) := by
    rw [Real.circleAverage_congr_codiscreteWithin he hR.ne']
    apply Real.circleAverage_mono_on_of_le_circle (hi.congr_codiscreteWithin he)
    rw [abs_of_pos hR]
    intro z h
    have h' := sphere_subset_closedBall h
    have hv := pk hd hw h
    have hnM := Real.log_nonneg hm
    by_cases hwz : Z z = 0
    · simp [B,hwz]; positivity
    have hq := real_est (by linarith) (hb z h').1 (hb c hmc).2 hfc hzc
      (hf c hmc).1 (hf z h').1 (hf z h').2 hwz
    have hzz := Real.log_le_log (norm_pos_iff.mpr hwz) (hb z h').2
    simp only [B,hwz,ite_false,A, Pi.add_apply,Pi.smul_apply, smul_eq_mul,U,W,Pi.mul_apply]
    have hmul := mul_le_mul_of_nonneg_left hq hv.1
    have hmul' := mul_le_mul_of_nonneg_right (show poissonKernel c w z ≤ K from hv.2)
      (show 0 ≤ 2 * Real.log M - Real.log ‖Z z‖ by linarith)
    linarith
  change Real.circleAverage (poissonKernel c w • U + K • W) c R ≤ _ at he'
  rw [Real.circleAverage_add hiP hiW.const_smul, hn.circleAverage_poissonKernel_smul hwa,
    Real.circleAverage_smul, smul_eq_mul] at he'
  exact (le_add_of_nonneg_right (mul_nonneg hK (jensen_lower hR hz hzc))).trans he'

private theorem local_deriv {F Z H : ℂ → ℂ} {c s : ℂ} {M R d : ℝ}
    (hd : 0 < d) (hs : ‖s-c‖ ≤ R-4*d)
    (hZ : AnalyticOnNhd ℂ Z (closedBall c R))
    (hh : ∀ z ∈ ball c (R+d), AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ F z = H z * Z z)
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (hb : ∀ z ∈ closedBall c R, ‖F z‖ ≤ M ∧ ‖Z z‖ ≤ M) :
    ‖deriv H s / H s‖ ≤ 2 * (R^2/d^2 * (2*(1 + Real.log M))) * R / d / d := by
  have hR : 0 < R := by linarith [norm_nonneg (s-c)]
  have hi : closedBall c R ⊆ ball c (R+d) :=
    closedBall_subset_ball (by linarith)
  have hM : 1 ≤ M := hfc.trans (hb c (mem_closedBall_self hR.le)).1
  have hlog := Real.log_nonneg hM
  have hm : s ∈ ball c (R+d) := by rw [mem_ball,dist_eq_norm]; linarith
  obtain ⟨L,h0,hL,hLe⟩ := logarithm (show 0 < R+d by linarith)
    (H:=H) (fun z hz => ⟨(hh z hz).1,(hh z hz).2.1⟩)
  let B := R^2/d^2 * (2*(1 + Real.log M))
  have hB : 0 < B := by unfold B; positivity
  have upper (w : ℂ) (hw : ‖w-c‖ ≤ R-d) : (L w).re ≤ B := by
    refine le_trans (boundary_log hR hd hw hZ (hL.mono hi) (H:=H)
      (fun z hz => ⟨(hh z (hi hz)).2.2,(hLe z (hi hz)).2⟩) hfc hzc hb) ?_
    unfold B
    gcongr
    linarith
  let f := fun z => L (z+c)
  have hf : DifferentiableOn ℂ f (ball 0 (R-d)) := by
    intro z hz
    have hh' : z+c ∈ ball c (R+d) := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
      rw [mem_ball,dist_zero_right] at hz
      linarith
    have hi' : DifferentiableAt ℂ (fun z => z+c) z := by fun_prop
    exact ((hL _ hh').differentiableAt.comp z hi').differentiableWithinAt
  have hf' : MapsTo f (ball 0 (R-d)) {z | z.re ≤ B} := by
    intro z hz
    apply upper
    rw [mem_ball,dist_zero_right] at hz
    simpa using hz.le
  have hs' : closedBall s d ⊆ ball c (R+d) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [mem_ball,dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub z s c]
  rw [← (hLe s hm).1]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hL.differentiableOn.diffContOnCl_ball hs')
  intro w hw
  have hw' : ‖w-c‖ ≤ R-3*d := by
    rw [mem_sphere,dist_eq_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub w s c]
  have hw0 : w-c ∈ ball (0:ℂ) (R-d) := by rw [mem_ball,dist_zero_right];linarith
  have he := Complex.borelCaratheodory_zero hB hf hf' (by linarith [norm_nonneg (w-c)]) hw0
    (by simpa [f] using h0)
  simp only [f,sub_add_cancel] at he
  exact he.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (show ‖w-c‖ ≤ R by linarith) (by positivity)) hd (by linarith))

private theorem geom {r R d θ σ : ℝ} (hr : 5 ≤ r) (_hσ : σ < 1/2)
    (hd : d = (σ-θ)/6) (hR : R = r-θ-2*d)
    (s : ℂ) (hs : σ ≤ s.re) (hs' : s.re ≤ 4) :
    ∃ c : ℂ, c.re = r ∧ c.im = s.im ∧ ‖s-c‖ ≤ R-4*d ∧ ‖c‖ ≤ r + |s.im| := by
  let c : ℂ := ⟨r,s.im⟩
  refine ⟨c,rfl,rfl,?_,?_⟩
  · have e : s-c = ((s.re - r : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · simpa [c,abs_of_nonneg (show 0 ≤ r by linarith)] using Complex.norm_le_abs_re_add_abs_im c

private theorem bound_upper {F Z H : ℂ → ℂ} {θ σ Y0 : ℝ}
    (hZ : AnalyticOnNhd ℂ Z (upper θ Y0))
    (hh : ∀ z ∈ upper θ Y0, AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ F z = H z * Z z)
    (hA : ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖F s‖ ∧ 1 ≤ ‖Z s‖)
    (hB : ∀ δ : ℝ, θ < δ → ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, δ ≤ s.re →
      ‖F s‖ ≤ M * (1 + ‖s‖)^2 ∧ ‖Z s‖ ≤ M * (1 + ‖s‖)^2)
    (hσ : θ < σ) (hσ' : σ < 1/2) :
    ∃ D Y1 : ℝ, 0 < D ∧ 0 ≤ Y1 ∧ Y0 < Y1 ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y1 ≤ s.im →
      ‖deriv H s / H s‖ ≤ D * (1 + Real.log (1 + |s.im|)) := by
  obtain ⟨r,hA',hr⟩ := (hA.and (eventually_ge_atTop 5)).exists
  let d := (σ-θ)/6
  let R := r-θ-2*d
  have hd : 0 < d := by unfold d; linarith
  have hR : 0 < R := by unfold R d; linarith
  obtain ⟨M,hM,hb⟩ := hB (θ+d) (by linarith)
  let T := M*(1+R+r)^2
  have ht : 0 < T := by
    have : 0 < r := by linarith
    unfold T
    positivity
  let W := 3 + |Real.log T|
  have hw : 0 < W := by unfold W; positivity
  let Y1 : ℝ := max 0 (Y0 + R + d + 1)
  have hY1_nonneg : 0 ≤ Y1 := le_max_left _ _
  have hY1_gt : Y0 < Y1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨2 * (R^2/d^2 * (2*W)) * R / d / d, Y1, by positivity, hY1_nonneg, hY1_gt, ?_⟩
  intro s hs hs' hsim
  obtain ⟨c,hcr,hcim,hsc,hcn⟩ := geom hr hσ' (r:=r) (R:=R) (d:=d) (θ:=θ) rfl rfl s hs hs'
  have hi : ball c (R+d) ⊆ upper θ Y0 := by
    intro z hz
    rw [mem_ball, dist_eq_norm'] at hz
    have hre := Complex.re_le_norm (c-z)
    rw [Complex.sub_re] at hre
    have him := Complex.im_le_norm (c-z)
    rw [Complex.sub_im] at him
    have hY1_r : Y0 + R + d + 1 ≤ Y1 := le_max_right _ _
    constructor
    · unfold R at hz; linarith
    · linarith
  have hi' : closedBall c R ⊆ upper θ Y0 := (closedBall_subset_ball (by linarith : R < R+d)).trans hi
  have hu (z : ℂ) (hz : z ∈ closedBall c R) :
      ‖F z‖ ≤ T*(1+|s.im|)^2 ∧ ‖Z z‖ ≤ T*(1+|s.im|)^2 := by
    rw [mem_closedBall,dist_eq_norm'] at hz
    have hz' : θ+d ≤ z.re := by
      have hh' := Complex.re_le_norm (c-z)
      rw [Complex.sub_re] at hh'
      unfold R at hz
      linarith
    have h1 : 1+‖z‖ ≤ (1+R+r)*(1+|s.im|) := by
      have hz'' := norm_sub_norm_le z c
      rw [norm_sub_rev] at hz''
      nlinarith [abs_nonneg s.im,mul_nonneg hR.le (abs_nonneg s.im),
        mul_nonneg (show 0 ≤ r by linarith) (abs_nonneg s.im)]
    have h2 : M*(1+‖z‖)^2 ≤ T*(1+|s.im|)^2 := by
      rw [show T = M*(1+R+r)^2 from rfl, mul_assoc, ← mul_pow]
      gcongr
    exact ⟨(hb z hz').1.trans h2,(hb z hz').2.trans h2⟩
  refine (local_deriv hd hsc (hZ.mono hi') (fun z hz => hh z (hi hz))
    (hA' c hcr).1 (hA' c hcr).2 hu).trans ?_
  have hlog : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by simp)
  have hsize : 1 + Real.log (T*(1+|s.im|)^2) ≤ W * (1 + Real.log (1+|s.im|)) := by
    rw [Real.log_mul ht.ne' (by positivity), Real.log_pow]
    unfold W
    norm_num
    linarith [le_abs_self (Real.log T), mul_nonneg (abs_nonneg (Real.log T)) hlog]
  calc
    _ ≤ 2 * (R^2/d^2 * (2 * (W * (1 + Real.log (1+|s.im|))))) * R / d / d := by
      gcongr
    _ = _ := by ring

end
end StripGrowthBI

open Filter Topology StripGrowthBI

/-- Cancel the common zero divisor and control the logarithmic derivative of
the residual quotient uniformly on each fixed strip with right edge 4. -/
theorem upperGrowthBN04 (P : ℕ → Bool) (θ C σ Y0 : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/4)
    (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    (hF : ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (remInt P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (reg P) s ∧ AnalyticAt ℂ zreg s)
    (hOrd : ∀ s : ℂ, θ < s.re → Y0 < s.im →
      analyticOrderAt (reg P) s = analyticOrderAt zreg s)
    (hσ : θ < σ) (hσ' : σ < 1/4) :
    ∃ (H : ℂ → ℂ) (K Y1 : ℝ), 0 < K ∧ 0 ≤ Y1 ∧ Y0 < Y1 ∧
      (∀ s : ℂ, θ < s.re → Y0 < s.im → AnalyticAt ℂ H s ∧ H s ≠ 0 ∧ reg P s = H s * zreg s) ∧
      (∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y1 ≤ s.im →
        ‖deriv H s / H s‖ ≤ K * (1 + Real.log (1 + |s.im|))) ∧
      (∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖reg P s‖ ∧ 1 ≤ ‖zreg s‖) := by
  have hθ1 : θ < 1 := by linarith only [hθ']
  let f := fun n => (counts P n : ℝ)
  have hf : ∀ n, 0 ≤ f n := fun _ => Nat.cast_nonneg _
  have h1 : f 1 = 1 := by simp [f, counts]
  have h : major θ C (partialCount f) := hA
  have hZ : AnalyticOnNhd ℂ zreg (field θ) := fun s hs => (hF s hs).2.2
  have hreg : AnalyticOnNhd ℂ (reg P) (field θ) := fun s hs => (hF s hs).2.1
  have hLarge : ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖reg P s‖ ∧ 1 ≤ ‖zreg s‖ := by
    filter_upwards [large_line hC hθ1.le h hf h1,
      large_line zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) rfl,
      eventually_gt_atTop θ] with r ha hb hr
    intro s hs
    rw [← identify hθ hθ1 hZ (show s ∈ field θ from (show θ < s.re by linarith))]
    exact ⟨ha s hs, hb s hs⟩
  obtain ⟨r0, hr0_large, hr0_gt⟩ := (hLarge.and (eventually_gt_atTop θ)).exists
  let p0 : ℂ := ⟨r0, Y0 + 1⟩
  have hp0 : p0 ∈ upper θ Y0 := ⟨hr0_gt, by simp [p0]⟩
  have hz0 : zreg p0 ≠ 0 := norm_pos_iff.mp (by linarith [(hr0_large p0 rfl).2])
  have hZ_up : AnalyticOnNhd ℂ zreg (upper θ Y0) := fun s hs => hZ s hs.1
  have hreg_up : AnalyticOnNhd ℂ (reg P) (upper θ Y0) := fun s hs => hreg s hs.1
  obtain ⟨H, hh⟩ := quotient_upper hp0 hz0 hreg_up hZ_up (fun s hs => hOrd s hs.1 hs.2)
  have hGrowth : ∀ δ : ℝ, θ < δ → ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, δ ≤ s.re →
      ‖reg P s‖ ≤ M * (1 + ‖s‖)^2 ∧ ‖zreg s‖ ≤ M * (1 + ‖s‖)^2 := by
    intro δ hδ
    obtain ⟨M,hm,hM⟩ := growth hC h hδ
    obtain ⟨N,hn,hN⟩ := growth zero_lt_one onesMajor (hθ.trans hδ)
    refine ⟨M+N,by positivity,fun s hs => ?_⟩
    rw [← identify hθ hθ1 hZ (show s ∈ field θ from hδ.trans_le hs), add_mul]
    exact ⟨(hM s hs).trans (le_add_of_nonneg_right (by positivity)),
      (hN s hs).trans (le_add_of_nonneg_left (by positivity))⟩
  obtain ⟨K, Y1, hK, hY1_nonneg, hY1_gt, hk⟩ :=
    bound_upper hZ_up hh hLarge hGrowth hσ (by linarith only [hσ'])
  exact ⟨H, K, Y1, hK, hY1_nonneg, hY1_gt, fun s h1 h2 => hh s ⟨h1, h2⟩, hk, hLarge⟩

end VariationBN04
