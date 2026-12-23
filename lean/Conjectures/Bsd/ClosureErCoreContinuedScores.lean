import Mathlib
import Conjectures.Bsd.ClosureErContinuedGlue
import Conjectures.Bsd.ClosureErEulerAnglesProd
import Conjectures.Bsd.ClosureRampSeriesLaplace
import Conjectures.Bsd.ClosureSummableCorrection
import Conjectures.Bsd.PortErLaplaceEstimateTransfer

open Set Filter
open scoped Topology

namespace ContinuedLaplaceAux

theorem halfplane_eq_of_real {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ g z)
    (hEq : ∀ t : ℝ, 1 < t → f (t : ℂ) = g (t : ℂ))
    {z : ℂ} (hz : 1 / 2 < z.re) : f z = g z := by
  let S : Set ℂ := {w | 1 / 2 < w.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected S := (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
  have hF : AnalyticOnNhd ℂ f S :=
    (show DifferentiableOn ℂ f S from fun w hw => (hf w hw).differentiableWithinAt).analyticOnNhd hS
  have hG : AnalyticOnNhd ℂ g S :=
    (show DifferentiableOn ℂ g S from fun w hw => (hg w hw).differentiableWithinAt).analyticOnNhd hS
  have hbase : (2 : ℂ) ∈ S := by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hcl : (2 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(2 : ℂ)}) := by
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    let t : ℝ := 2 + ε / 2
    have ht : 2 < t := by dsimp [t]; linarith
    refine ⟨(t : ℂ), ⟨hEq t (by linarith), ?_⟩, ?_⟩
    · intro hm
      have h := congrArg Complex.re (mem_singleton_iff.mp hm)
      norm_num at h
      linarith
    · rw [dist_eq_norm, show (2 : ℂ) - (t : ℂ) = ((2 - t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)]
      dsimp [t]
      linarith
  have hFreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), f w = g w :=
    mem_closure_ne_iff_frequently_within.mp hcl
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hconn hbase hFreq hz

end ContinuedLaplaceAux


open Set Filter MeasureTheory
open scoped Topology

namespace ContinuedLaplaceAux

noncomputable def CLap (K : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (K x : ℂ)

private theorem integrable_shifted_pow_exp (a : ℝ) (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x + 1)^m * Real.exp (-a * (x + 1))) (Ioi (0 : ℝ)) := by
  let T : ℝ → ℝ := fun t => t^m * Real.exp (-a * t)
  have hT : IntegrableOn T (Ioi (0 : ℝ)) := by
    simpa [T, Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := a)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hT1 : IntegrableOn T (Ioi (1 : ℝ)) :=
    hT.mono_set (Ioi_subset_Ioi (by norm_num))
  have hemb : MeasurableEmbedding (fun t : ℝ => t + 1) :=
    (Homeomorph.addRight (1 : ℝ)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ => t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage hemb).2 hT1
  rw [hpre] at h
  exact h

theorem differentiableAt_cLap (K : ℝ → ℝ) (hK : Continuous K)
    (hpoly : ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧ ∀ x, 0 ≤ x → |K x| ≤ C * (1 + x)^n)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (CLap K) z := by
  rcases hpoly with ⟨C, n, hC, hn⟩
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let a := z.re / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let s := {w : ℂ | a < w.re}
  have hzs : z ∈ s := by change a < z.re; dsimp [a]; linarith
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzs
  let F : ℂ → ℝ → ℂ := fun w x => Complex.exp (-w * (x : ℂ)) * (K x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w x => Complex.exp (-w * (x : ℂ)) * (-(x : ℂ)) * (K x : ℂ)
  let B : ℝ → ℝ := fun x => (C * Real.exp a) * ((x + 1)^(n+1) * Real.exp (-a * (x + 1)))
  have hB : Integrable B μ :=
    (show Integrable (fun x : ℝ => (x + 1)^(n+1) * Real.exp (-a * (x + 1))) μ from
      integrable_shifted_pow_exp a ha (n+1)).const_mul (C * Real.exp a)
  have hBeq (x : ℝ) : B x = Real.exp (-a*x) * (C * (1+x)^(n+1)) := by
    dsimp only [B]
    rw [show -a * (x+1) = -a*x - a by ring, Real.exp_sub]
    field_simp [Real.exp_ne_zero]
    ring
  have hFn (w : ℂ) : Continuous (F w) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hK)
  have hF'n (w : ℂ) : Continuous (F' w) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.neg)).mul (Complex.continuous_ofReal.comp hK)
  have hae : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hexp (w : ℂ) (x : ℝ) :
      ‖Complex.exp (-w * (x : ℂ))‖ = Real.exp (-w.re*x) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hexp_le (w : ℂ) (hw : w ∈ s) (x : ℝ) (hx : 0 ≤ x) :
      ‖Complex.exp (-w * (x : ℂ))‖ ≤ Real.exp (-a*x) := by
    rw [hexp]
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right (show a ≤ w.re from hw.le) hx)
  have hscale (x : ℝ) (hx : 0 ≤ x) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1+x) :
      t * |K x| ≤ C * (1+x)^(n+1) := by
    calc
      t * |K x| ≤ t * (C * (1+x)^n) := mul_le_mul_of_nonneg_left (hn x hx) ht
      _ ≤ (1+x) * (C * (1+x)^n) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = C * (1+x)^(n+1) := by rw [pow_succ]; ring
  have hFi : Integrable (F z) μ := by
    refine hB.mono' (hFn z).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [hBeq, show ‖F z x‖ =
       ‖Complex.exp (-z * (x : ℂ))‖ * |K x| by simp [F, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul (hexp_le z hzs x hx.le)
      (by simpa only [one_mul] using hscale x hx.le 1 zero_le_one (by linarith))
      (abs_nonneg _) (Real.exp_pos _).le
  have hbnd : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F' w x‖ ≤ B x := by
    filter_upwards [hae] with x hx w hw
    rw [hBeq, show ‖F' w x‖ =
       ‖Complex.exp (-w*(x:ℂ))‖ * (x * |K x|) by
      simp [F', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, mul_assoc]]
    exact mul_le_mul (hexp_le w hw x hx.le)
      (hscale x hx.le x hx.le (by linarith)) (by positivity) (Real.exp_pos _).le
  have hder (w : ℂ) (x : ℝ) : HasDerivAt (F · x) (F' w x) w := by
    simpa [F, F', neg_mul] using
      (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp.mul_const (K x : ℂ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := B) hs
    (Eventually.of_forall fun w => (hFn w).aestronglyMeasurable)
    hFi (hF'n z).aestronglyMeasurable hbnd hB
    (Eventually.of_forall fun x w _ => hder w x)
  exact h.2.differentiableAt

theorem cLap_ofReal (K : ℝ → ℝ) (σ : ℝ) :
    CLap K (σ : ℂ) = ((∫ x in Ioi (0:ℝ), Real.exp (-σ*x) * K x) : ℝ) := by
  unfold CLap
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [Complex.ofReal_mul, Complex.ofReal_neg]

theorem cLap_ofReal_re (K : ℝ → ℝ) (σ : ℝ) :
    (CLap K (σ : ℂ)).re = ∫ x in Ioi (0:ℝ), Real.exp (-σ*x) * K x := by
  rw [cLap_ofReal, Complex.ofReal_re]

end ContinuedLaplaceAux


open Polynomial Filter Topology MeasureTheory
open scoped BigOperators Classical Topology Polynomial
noncomputable section
namespace ContinuedScoresLocal

/- The finite-place factor lemma is adapted from the Apache-2.0 OpenAI/math source
   at 25d68c071b4859f800ddbe07a3d51f37830104d2, as ported in
   Conjectures.Bsd.LfunctionRational.Part60. Changes: local names and independent
   lifting of the elementary point bound. See the repository license. -/
open WeierstrassCurve.Affine in
private theorem point_card_bound {K : Type*} [Field K] [Finite K] (W : WeierstrassCurve K) :
    0 < Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change 0 < Nat.card (Option pts) ∧ Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.toAffine.Equation x)
  let f : pts → Bool × K := fun ⟨(x,y),_⟩ => (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.toAffine.Equation x y) (hne : y ≠ y₀ x) :
      y = W.toAffine.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y,h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he,rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  refine ⟨Nat.card_pos, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

abbrev pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := pFact p

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)


private lemma quad {p a : ℝ} {z : ℂ} (hp : 1 < p) (ha : |a| ≤ p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (a:ℂ)*z + p*z^2 ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [pow_two] at hr hi
  have h₁ := Complex.abs_re_le_norm z
  by_cases him : z.im = 0
  · rw [him] at hr
    have hzre : |z.re| ≤ p⁻¹ := h₁.trans hz
    have hprod : a * z.re ≤ 1 := by
      have h0 : |a| * |z.re| ≤ p * p⁻¹ := mul_le_mul ha hzre (abs_nonneg _) (by linarith)
      rw [mul_inv_cancel₀ (by linarith)] at h0
      exact (le_abs_self _).trans (by rwa [abs_mul])
    have hz0 : z.re ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    have hsq : 0 < p * (z.re * z.re) := mul_pos (by linarith) (mul_self_pos.mpr hz0)
    linarith
  have hr' : 2*p*z.re = a := mul_right_cancel₀ him (by linarith)
  have hs : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm]; rfl
  have hnorm : p*‖z‖^2 = 1 := by rw [← hr'] at hr; nlinarith
  have hle : p*‖z‖ ≤ 1 := by
    rw [← mul_inv_cancel₀ (show p ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  have : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  rw [sq, ← mul_assoc] at hnorm
  exact (not_le_of_gt this) (hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hle))


lemma den_ne (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    den E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hz1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den lp WeierstrassCurve.localPolynomial
  rw [res_card]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero ((res_card p).symm ▸ p.property.ne_zero)
    have h := point_card_bound W
    rw [res_card] at h
    have ha : |(p.val : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ p.val := by
      have h1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h.1
      have h2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * p.val + 1 := by exact_mod_cast h.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [W, eval₂_mul] using quad hp ha hz

  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hz1
      simp at hz1
    split
    · rw [eval₂_add, eval₂_one, eval₂_X]
      intro h
      rw [eq_neg_of_add_eq_zero_right h] at hz1
      simp at hz1
    · simp

lemma basePow_eq (p : Nat.Primes) (s : ℂ) :
    basePow p s = Complex.exp ((Real.log p.val : ℂ) * -s) := by
  rw [basePow, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero),
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

def factor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ := (den E p s)⁻¹

lemma localFactor_reg (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z => factor E z p) s ∧ factor E s p ≠ 0 := by
  refine ⟨AnalyticAt.inv ?_ (den_ne E p hs), inv_ne_zero (den_ne E p hs)⟩
  change AnalyticAt ℂ (den E p) s
  rw [show den E p = fun z => _ from funext (den.eq_def E p)]
  simp_rw [eval₂_eq_eval_map, basePow_eq]
  exact Differentiable.analyticAt (by fun_prop) _



private def tentAt (w t : ℝ) : ℝ := max (w - |t|) 0

private def momentR (w s : ℝ) : ℝ :=
  if s = 0 then w ^ 2 else
    ((Real.exp (w*s)-1)*(1-Real.exp (-(w*s))))/s^2

private def momentC (w : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp ((w:ℂ)*s)-1)*(1-Complex.exp (-((w:ℂ)*s))))/s^2

private lemma tent_ramps (w t : ℝ) (hw : 0 ≤ w) :
    tentAt w t = max (t+w) 0 - 2*max t 0 + max (t-w) 0 := by
  unfold tentAt
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_left (by linarith : 0 ≤ t+w)]
    by_cases H : t ≤ w
    · rw [max_eq_left (by linarith : 0 ≤ w-t), max_eq_right (by linarith : t-w ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : w-t ≤ 0), max_eq_left (by linarith : 0 ≤ t-w)]
      ring
  · rw [abs_of_neg (lt_of_not_ge ht), max_eq_right (le_of_not_ge ht),
      max_eq_right (by linarith : t-w ≤ 0)]
    simp only [sub_neg_eq_add, add_comm w t]
    ring

private lemma scaled_decay {ι : Type*} (b y : ι → ℝ) {s : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : 1 ≤ s)
    (h : Summable (fun i => |b i| * Real.exp (-y i))) :
    Summable (fun i => b i * Real.exp (-s*y i)) := by
  refine Summable.of_norm_bounded h fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)

private theorem patch_laplace {ι : Type*} [Countable ι] (b y : ι → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hy : ∀ i, w ≤ y i)
    (hbase : Summable (fun i => |b i| * Real.exp (-y i)))
    (patch : ℝ → Finset ι)
    (hpatch : ∀ x i, b i * tentAt w (x-y i) ≠ 0 → i ∈ patch x) :
    let K := fun x : ℝ => ∑ i ∈ patch x, b i * tentAt w (x-y i)
    Continuous K ∧ ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x) * K x)
        = momentR w s * ∑' i, b i * Real.exp (-s * y i) := by
  classical
  intro K
  have hy0 (i : ι) : 0 ≤ y i := hw.trans (hy i)
  let T (d : ℝ) (x : ℝ) := ∑' i, b i * max (x-(y i+d)) 0
  have hshift (d : ℝ) : Summable (fun i => |b i| *Real.exp (-(y i+d))) := by
    convert hbase.mul_right (Real.exp (-d)) using 1
    ext i
    rw [show -(y i+d) = -y i + -d by ring, Real.exp_add]
    ring
  have hsum (d x : ℝ) : Summable (fun i => b i * max (x-(y i+d)) 0) := by
    refine Summable.of_norm_bounded ((hshift d).mul_right (Real.exp x)) fun i => ?_
    rw [Real.norm_eq_abs]
    exact Ramps.bound _ _ _
  have hK (x : ℝ) : K x = T (-w) x - 2*T 0 x + T w x := by
    rw [← (hsum 0 x).tsum_mul_left, ← (hsum (-w) x).tsum_sub ((hsum 0 x).mul_left 2),
      ← ((hsum (-w) x).sub ((hsum 0 x).mul_left 2)).tsum_add (hsum w x)]
    change ∑ i ∈ patch x, b i * tentAt w (x-y i) = _
    have ht : (∑' i : ι, b i * tentAt w (x-y i)) =
        ∑ i ∈ patch x, b i * tentAt w (x-y i) :=
      tsum_eq_sum (fun i hi => not_ne_iff.mp (mt (hpatch x i) hi))
    rw [← ht]
    apply tsum_congr
    intro i
    rw [tent_ramps _ _ hw]
    simp only [sub_eq_add_neg, add_zero]
    rw [show x + -(y i + -w) = x + -y i + w by ring,
      show x + -(y i + w) = x + -y i + -w by ring]
    ring
  have hramp (d s : ℝ) (hd : ∀ i, 0 ≤ y i+d) (hs : 1<s) :=
    Conjectures.Bsd.ClosureRampSeriesLaplace b (fun i => y i+d) hd (hshift d) s hs
  have hdMinus (i : ι) : 0 ≤ y i + -w := by linarith [hy i]
  have hd₀ (i : ι) : 0 ≤ y i + 0 := by simpa using hy0 i
  have hdPlus (i : ι) : 0 ≤ y i + w := add_nonneg (hy0 i) hw
  refine ⟨?_,?_⟩
  · have eq : K = fun x => T (-w) x - 2*T 0 x + T w x := funext hK
    rw [eq]
    exact (((hramp (-w) 2 hdMinus (by norm_num)).1).sub
      ((continuous_const (y := (2:ℝ))).mul (hramp 0 2 hd₀ (by norm_num)).1)).add
      (hramp w 2 hdPlus (by norm_num)).1
  · intro s hs
    let O := Set.Ioi (0:ℝ)
    let V (d : ℝ) (x : ℝ) := T d x * Real.exp (-s*x)
    have vMinus : IntegrableOn (V (-w)) O := (hramp (-w) s hdMinus hs).2.1
    have v₀ : IntegrableOn (V 0) O := (hramp 0 s hd₀ hs).2.1
    have vPlus : IntegrableOn (V w) O := (hramp w s hdPlus hs).2.1
    have vin (d : ℝ) (hd : ∀ i, 0 ≤ y i+d) :
        (∫ x in O, V d x) =
          (Real.exp (-s*d)*(∑' i, b i * Real.exp (-s*y i)))/s^2 := by
      rw [(hramp d s hd hs).2.2]
      congr 1
      rw [← (scaled_decay b y hy0 hs.le hbase).tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [show -s*(y i+d) = -s*d + -s*y i by ring, Real.exp_add]
      ring
    have intEq : (∫ x in O, Real.exp (-s*x)*K x) =
        ∫ x in O, V (-w) x - 2*V 0 x + V w x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-s*x)*K x = V (-w) x - 2*V 0 x + V w x
        rw [hK]
        dsimp [V]
        ring
    change (∫ x in O, Real.exp (-s*x)*K x) = _
    have hIA :
        (∫ x in O, V (-w) x - 2*V 0 x + V w x) =
          (∫ x in O, V (-w) x - 2*V 0 x) + ∫ x in O, V w x :=
      integral_add (vMinus.sub (v₀.const_mul 2)) vPlus
    have hIS :
        (∫ x in O, V (-w) x - 2*V 0 x) =
          (∫ x in O, V (-w) x) - ∫ x in O, 2*V 0 x :=
      integral_sub vMinus (v₀.const_mul 2)
    rw [intEq, hIA,hIS, integral_const_mul, vin _ hdMinus, vin _ hd₀, vin _ hdPlus]
    have hs0 : s ≠ 0 := by linarith
    have he : Real.exp (w*s)*Real.exp (-(w*s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [momentR, if_neg hs0]
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [show -s * -w = w*s by ring, show -s*w = -(w*s) by ring]
    linear_combination he * (∑' i, b i * Real.exp (-s*y i)) / s^2

private lemma continuous_moment (w : ℝ) : ContinuousAt (momentR w) 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  have hd₁ : HasDerivAt (fun s : ℝ => Real.exp (w*s)) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul w).exp)
  have hd₂ : HasDerivAt (fun s : ℝ => Real.exp (-(w*s))) (-w) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).const_mul w).neg).exp)
  have h₁ := hd₁.tendsto_slope_zero
  have h₂ := hd₂.tendsto_slope_zero.neg
  simp only [neg_neg] at h₂
  change Tendsto (momentR w) (𝓝[≠] (0:ℝ)) (𝓝 (momentR w 0))
  have hz : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  rw [show momentR w 0 = w^2 by simp [momentR], pow_two]
  refine (h₁.mul h₂).congr' (hz.mono fun s hs => ?_)
  simp only [momentR, if_neg hs, zero_add, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul]
  ring

private lemma momentC_regular (w : ℝ) (hw : 0 < w) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (momentC w) s ∧ momentC w s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hel : Complex.exp ((w:ℂ)*s) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  have her : Complex.exp (-((w:ℂ)*s)) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  constructor
  · unfold momentC
    exact (show DifferentiableAt ℂ
      (fun t : ℂ => (Complex.exp ((w:ℂ)*t)-1)*(1-Complex.exp (-((w:ℂ)*t)))) s by
      fun_prop).div (by fun_prop) (pow_ne_zero _ hs0)
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hel) (sub_ne_zero.mpr her.symm))
      (pow_ne_zero _ hs0)

private lemma moment_ofReal (w s : ℝ) (hs : s ≠ 0) :
    momentC w (s:ℂ) = (momentR w s : ℂ) := by
  simp only [momentC, momentR, if_neg hs, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow]

private abbrev Idx := Nat.Primes × ℕ+
private abbrev ShortIdx := Nat.Primes × Bool

private def plog (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)
private def timeOf (q : Idx) : ℝ := (q.2.val : ℝ) * plog q.1

private lemma plog_pos (p : Nat.Primes) : 0 < plog p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private lemma plog_lower (p : Nat.Primes) : Real.log 2 ≤ plog p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

private lemma timeOf_ge (q : Idx) : plog q.1 ≤ timeOf q := by
  have hk : (1:ℝ) ≤ q.2.val := by exact_mod_cast q.2.pos
  exact le_mul_of_one_le_left (plog_pos _).le hk

private lemma timeOf_pos (q : Idx) : 0 < timeOf q :=
  (plog_pos _).trans_le (timeOf_ge _)

private theorem summable_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => Real.exp (-u * timeOf q)) := by
  let R : ℝ := Real.exp (-u * Real.log 2)
  let A (p : Nat.Primes) : ℝ := Real.exp (-u * plog p)
  have hA : Summable A := by
    have h := (Real.summable_nat_rpow_inv.mpr hu).comp_injective
      (Subtype.val_injective (p := Nat.Prime))
    refine h.congr fun p => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    change ((p.val:ℝ)^u)⁻¹ = A p
    rw [← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp]
    dsimp only [A,plog]
    congr 1
    ring
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := by
    dsimp only [R]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith)
      (Real.log_pos (by norm_num)))
  have hGeom : Summable (fun k : ℕ+ => R ^ (k.val-1)) := by
    have hNat : Summable (fun n : ℕ => R ^ (n-1)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hR0 hR1
    exact hNat.comp_injective Subtype.val_injective
  have hProd := Summable.mul_of_nonneg hA hGeom
    (fun _ => (Real.exp_pos _).le) (fun _ => pow_nonneg hR0 _)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hProd
  intro q
  have hk : (q.2.val : ℝ) = ((q.2.val-1 : ℕ):ℝ)+1 := by
    rw [Nat.cast_sub q.2.pos]
    norm_num
  have he : Real.exp (-u*timeOf q) = A q.1 * A q.1 ^ (q.2.val-1) := by
    dsimp only [A,timeOf]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hk]
    ring
  rw [he]
  have hAR : A q.1 ≤ R := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (plog_lower _) (by linarith))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hAR _) (Real.exp_pos _).le

private theorem summable_log_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => plog q.1 * Real.exp (-u * timeOf q)) := by
  let δ : ℝ := (u-1)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hu' : 1 < u-δ := by dsimp [δ]; linarith
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (plog_pos _).le (Real.exp_pos _).le) ?_
    ((summable_time (u-δ) hu').mul_left δ⁻¹)
  intro q
  have hl : plog q.1 ≤ Real.exp (δ*timeOf q)/δ := by
    apply (le_div_iff₀ hd).mpr
    have h₀ := mul_le_mul_of_nonneg_left (timeOf_ge q) hd.le
    linarith [Real.add_one_le_exp (δ*timeOf q)]
  calc
    plog q.1 * Real.exp (-u*timeOf q)
        ≤ (Real.exp (δ*timeOf q)/δ)*Real.exp (-u*timeOf q) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (-(u-δ)*timeOf q) := by
      rw [div_eq_mul_inv, mul_comm (Real.exp _) δ⁻¹, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def aCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.1 ∈ S then 2 * Real.cos (q.2.val * θ q.1) else 0

private lemma aCoeff_abs (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) :
    |aCoeff S θ q| ≤ 2 := by
  unfold aCoeff
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.abs_cos_le_one ((q.2.val:ℝ)*θ q.1)]
  · norm_num

private def corrCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.2.val ≤ 2 then 0 else aCoeff S θ q

private def expAt (q : Idx) (z : ℂ) : ℂ :=
  Complex.exp (-(z+1/2) * (timeOf q:ℂ))

private def dPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  (((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)) * expAt q z

private def pPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * aCoeff S θ q : ℝ):ℂ) * expAt q z

private def tPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * corrCoeff S θ q : ℝ):ℂ) * expAt q z

private def Dsum (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, dPiece S θ q z

private def Pfull (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, pPiece S θ q z

private def Ptail (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, tPiece S θ q z

private lemma expAt_norm (q : Idx) (z : ℂ) :
    ‖expAt q z‖ = Real.exp (-(z.re+1/2)*timeOf q) := by
  rw [expAt, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.one_re, mul_zero,sub_zero]

private lemma expAt_bound (q : Idx) (z : ℂ) (a : ℝ) (ha : a ≤ z.re) :
    ‖expAt q z‖ ≤ Real.exp (-(a+1/2)*timeOf q) := by
  rw [expAt_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (timeOf_pos _).le)

private lemma expAt_deriv (q : Idx) (z : ℂ) :
    HasDerivAt (expAt q) (expAt q z * -(timeOf q:ℂ)) z := by
  change HasDerivAt (fun t : ℂ => Complex.exp (-(t+1/2)*(timeOf q:ℂ)))
    (Complex.exp (-(z+1/2)*(timeOf q:ℂ)) * -(timeOf q:ℂ)) z
  simpa only [one_mul,Pi.neg_apply,id_eq,neg_mul] using
    ((((hasDerivAt_id z).add_const (1/2:ℂ)).neg.mul_const (timeOf q:ℂ)).cexp)

private lemma dPiece_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) :
    HasDerivAt (dPiece S θ q) (-pPiece S θ q z) z := by
  have h := (expAt_deriv q z).const_mul ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)
  have he : ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ) *
      (expAt q z * -(timeOf q:ℂ)) = -pPiece S θ q z := by
    simp only [pPiece,timeOf,Complex.ofReal_mul,Complex.ofReal_div,neg_mul,Complex.ofReal_natCast]
    have hk : ((q.2.val:ℕ):ℂ) ≠ 0 := by exact_mod_cast q.2.pos.ne'
    field_simp [hk]
    <;> ring
  rw [he] at h
  exact h

private theorem Dsum_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-Pfull S θ z) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  let u := fun q : Idx => 2 * Real.exp (-(a+1/2)*timeOf q)
  have hu : Summable u := (summable_time _ (by linarith)).mul_left 2
  have hf (q : Idx) : DifferentiableOn ℂ (dPiece S θ q) O :=
    fun s _ => (dPiece_deriv S θ q s).differentiableAt.differentiableWithinAt
  have hle (q : Idx) (s : ℂ) (hs : s ∈ O) : ‖dPiece S θ q s‖ ≤ u q := by
    rw [dPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div]
    have hk : (1:ℝ)≤q.2.val := by exact_mod_cast q.2.pos
    rw [abs_of_nonneg (by positivity : 0≤(q.2.val:ℝ))]
    have hcoef : |aCoeff S θ q|/(q.2.val:ℝ) ≤ 2 := by
      exact (div_le_iff₀ (by positivity)).mpr
        ((aCoeff_abs S θ q).trans (by linarith))
    exact mul_le_mul hcoef (expAt_bound q s a hs.le) (norm_nonneg _) (by norm_num)
  have Hd := Complex.differentiableOn_tsum_of_summable_norm hu hf hOpen hle
  have Hs := Complex.hasSum_deriv_of_summable_norm hu hf hOpen hle hz'
  have h₁ : HasDerivAt (Dsum S θ) (deriv (Dsum S θ) z) z :=
    (Hd.differentiableAt (hOpen.mem_nhds hz')).hasDerivAt
  have h₂ : HasSum (fun q => -pPiece S θ q z) (deriv (Dsum S θ) z) := by
    change HasSum (fun q => -pPiece S θ q z) (deriv (fun w => ∑' q, dPiece S θ q w) z)
    convert Hs using 1
    funext q
    exact (dPiece_deriv S θ q z).deriv.symm
  rw [← h₂.tsum_eq, tsum_neg] at h₁
  exact h₁

private theorem Pfull_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : Summable (fun q : Idx => pPiece S θ q z) := by
  refine Summable.of_norm_bounded ((summable_log_time (z.re+1/2) (by linarith)).mul_left 2)
    fun q => ?_
  rw [pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (plog_pos _),expAt_norm]
  calc
    _ ≤ plog q.1 * 2 * Real.exp (-(z.re+1/2)*timeOf q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ q) (plog_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

private theorem corr_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Summable (fun q : Idx => |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2)) := by
  have hb (q : Idx) : |corrCoeff S θ q| ≤ 2 := by
    unfold corrCoeff
    split
    · norm_num
    · exact aCoeff_abs S θ q
  have H := Conjectures.Bsd.ClosureSummableCorrection S (corrCoeff S θ)
      (fun _ _ => 0) hS hb (Filter.Eventually.of_forall fun p k hk => by
        simp only [corrCoeff, hk, ite_true])
  convert H using 1
  ext q
  simp only [timeOf,plog,mul_zero,ite_self,zero_sub,abs_neg,abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  ring

private lemma tPiece_bound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ)
    (hz : 0 ≤ z.re) :
    ‖tPiece S θ q z‖ ≤ |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2) := by
  rw [tPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,expAt_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [timeOf_pos q])) (abs_nonneg _)

private theorem Ptail_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Ptail S θ) z := by
  let O : Set ℂ := {s | 0 < s.re}
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (corr_summable S θ hS)
    (fun q z _ => by
      have h := (expAt_deriv q z).const_mul ((plog q.1 * corrCoeff S θ q:ℝ):ℂ)
      exact h.differentiableAt.differentiableWithinAt)
    hOpen (fun q z hz => tPiece_bound S θ q z hz.le)
  exact H.differentiableAt (hOpen.mem_nhds hz)

private theorem Ptail_abs_cont (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Continuous (fun x : ℝ => Ptail S θ (|x|:ℝ)) := by
  unfold Ptail
  exact continuous_tsum (fun q => by unfold tPiece expAt; fun_prop)
    (corr_summable S θ hS) (fun q x => tPiece_bound S θ q (|x|:ℝ) (by simp))

private def liftShort (i : ShortIdx) : Idx :=
  (i.1, if i.2 then 2 else 1)

private lemma liftShort_inj : Function.Injective liftShort := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ e
  obtain rfl : p = p' := congrArg Prod.fst e
  cases b <;> cases b' <;> simp_all [liftShort]

private lemma liftShort_val (q : ShortIdx) :
    ((liftShort q).2.val : ℝ) = if q.2 then 2 else 1 := by
  rcases q with ⟨p,b⟩; cases b <;> rfl

private lemma liftShort_range (q : Idx) (hq : q.2.val≤2) :
    q ∈ Set.range liftShort := by
  refine ⟨(q.1, decide (q.2.val=2)), Prod.ext rfl ?_⟩
  apply Subtype.ext
  have h := q.2.pos
  by_cases h2 : q.2.val=2
  · simp only [liftShort,h2,decide_true,ite_true]
    exact h2.symm
  · have h1 : q.2.val=1 := by omega
    simp only [liftShort,h2,decide_false,ite_false]
    exact h1.symm

private def shortTime (q : ShortIdx) : ℝ := timeOf (liftShort q)

private def shortCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) : ℝ :=
  plog q.1 * Real.exp (-shortTime q / 2) * aCoeff S θ (liftShort q)

private def Pshort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : ShortIdx, (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ))

private lemma short_exp (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) (z : ℂ) :
    (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ)) =
      pPiece S θ (liftShort q) z := by
  simp only [shortCoeff,shortTime,pPiece,liftShort,expAt,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_right_comm (plog q.1 : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem pitch_split (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) {z : ℂ}
    (hz : 1/2 < z.re) : Pfull S θ z = Pshort S θ z + Ptail S θ z := by
  let f (q : Idx) := if q.2.val≤2 then pPiece S θ q z else 0
  have ht : Summable (fun q => tPiece S θ q z) :=
    Summable.of_norm_bounded (corr_summable S θ hS)
      (fun q => tPiece_bound S θ q z (by linarith))
  have heq (q : Idx) : pPiece S θ q z = f q + tPiece S θ q z := by
    by_cases h : q.2.val≤2 <;> simp [f,tPiece,corrCoeff,pPiece,h]
  have hf : Summable f := ((Pfull_summable S θ hz).sub ht).congr fun q => by
    rw [heq]
    ring
  have hsmall : ∀ q : ShortIdx, (liftShort q).2.val≤2 := by
    rintro ⟨p,b⟩; cases b
    · change 1 ≤ 2; decide
    · change 2 ≤ 2; decide
  have hfs : Function.support f ⊆ Set.range liftShort := by
    intro q hq
    by_cases h : q.2.val≤2
    · exact liftShort_range q h
    · exact False.elim (hq (if_neg h))
  have eqShort : Pshort S θ z = ∑' q : Idx, f q := by
    rw [Pshort, ← liftShort_inj.tsum_eq hfs]
    exact tsum_congr fun q => by rw [short_exp, show f (liftShort q) = _ from if_pos (hsmall q)]
  unfold Pfull Ptail
  simp_rw [heq]
  rw [hf.tsum_add ht,eqShort]

private theorem short_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Summable (fun q : ShortIdx => |shortCoeff S θ q| * Real.exp (-shortTime q)) := by
  have H := ((summable_log_time (3/2) (by norm_num)).mul_left 2).comp_injective liftShort_inj
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ H
  intro q
  simp only [Function.comp_def,shortCoeff,shortTime,abs_mul,abs_of_pos (plog_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ plog q.1 * Real.exp (-timeOf (liftShort q)/2)*2 * Real.exp (-timeOf (liftShort q)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ (liftShort q))
          (mul_nonneg (plog_pos _).le (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_right_comm (plog q.1) _ 2, mul_assoc (_*2), ← Real.exp_add]
      rw [show -timeOf (liftShort q)/2 + -timeOf (liftShort q) =
        -(3/2:ℝ)*timeOf (liftShort q) by ring]
      rw [mul_comm (plog q.1) 2, mul_assoc]
      rfl

private lemma Pshort_ofReal (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℝ) :
    Pshort S θ (s:ℂ) = ((∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q)):ℝ) := by
  rw [Pshort,Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

private theorem Pshort_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    {z : ℂ} (hz : 1/2 < z.re) : DifferentiableAt ℂ (Pshort S θ) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (((summable_log_time (a+1/2) (by linarith)).mul_left 2).comp_injective liftShort_inj)
    (fun q => show DifferentiableOn ℂ
      (fun s : ℂ => (shortCoeff S θ q:ℂ) * Complex.exp (-s*(shortTime q:ℂ))) O by fun_prop)
    hOpen ?_
  · exact H.differentiableAt (hOpen.mem_nhds hz')
  · intro q s hs
    rw [short_exp,pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (plog_pos _)]
    have hcoef : plog q.1 * |aCoeff S θ (liftShort q)| ≤ 2*plog q.1 :=
      (mul_le_mul_of_nonneg_left (aCoeff_abs S θ _) (plog_pos _).le).trans_eq (mul_comm _ _)
    simpa only [Function.comp_def, liftShort, mul_assoc] using
      mul_le_mul hcoef (expAt_bound (liftShort q) s a hs.le)
        (norm_nonneg _) (mul_nonneg (by norm_num) (plog_pos _).le)

private def badProduct (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ T, factor E s p

private theorem bad_regular (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes)
    (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (badProduct E T) s ∧ badProduct E T s ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [badProduct,Finset.prod_empty]
      exact ⟨analyticAt_const,one_ne_zero⟩
  | @insert p T hp ih =>
      have hlocal := localFactor_reg E p hs
      have he : badProduct E (insert p T) = fun z => factor E z p * badProduct E T z := by
        funext z
        exact Finset.prod_insert hp
      rw [he]
      exact ⟨hlocal.1.mul ih.1,mul_ne_zero hlocal.2 ih.2⟩

private theorem euler_D (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (s : ℂ) (hs : 1/2 < s.re) :
    HasProd (factor E (1+s)) (badProduct E hS.toFinset (1+s) * Complex.exp (Dsum S θ s)) := by
  classical
  have H := Conjectures.Bsd.ClosureErEulerAnglesProd E S θ hN hS s hs
  have eq : Dsum S θ s = ∑' q : Idx,
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
       Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ)) := by
    unfold Dsum
    refine tsum_congr fun q => ?_
    by_cases h : q.1 ∈ S <;> simp only [dPiece,expAt,timeOf,plog,aCoeff,h,ite_true,ite_false,zero_div]
  rw [eq]
  exact H

private theorem closeScores (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (r : ℕ) (K : ℝ → ℝ) (w : ℝ) (hw : 0 < w) (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (hK : Continuous K)
    (hpoly : ∃ (C : ℝ) (n : ℕ), 0<C ∧ ∀ x, 0≤x → |K x|≤C*(1+x)^n)
    (hL : ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K x) =
        momentR w s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q))
    (hScores : ∀ c : ℝ, c < (r:ℝ) →
      ∀ᶠ σ : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        σ*(∫ x in Set.Ioi (0:ℝ), Real.exp (-σ*x)*K x) ≤ -(w^2)*c) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) ∧
      (∀ s : ℂ, 1<s.re → DifferentiableAt ℂ L s) ∧
      (∀ s : ℂ, 1<s.re → L s ≠ 0) ∧
      ∀ c : ℝ, c < (r:ℝ) → ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        c < x*(logDeriv L (1+(x:ℂ))).re := by
  classical
  let A := ContinuedLaplaceAux.CLap K
  let bad := badProduct E hS.toFinset
  let pitch (z : ℂ) : ℂ := A z / momentC w z + Ptail S θ z
  have hA (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ A s :=
    ContinuedLaplaceAux.differentiableAt_cLap K hK hpoly hs
  have hProd (s : ℂ) (hs : 1/2 < s.re) :
      DifferentiableAt ℂ (fun z => momentC w z * Pshort S θ z) s :=
    (momentC_regular w hw s (by linarith)).1.mul (Pshort_diff S θ hs)
  have hRe (x : ℝ) (hx : 1 < x) :
      A (x:ℂ) = momentC w (x:ℂ) * Pshort S θ (x:ℂ) := by
    rw [show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x (by linarith), Pshort_ofReal, ← Complex.ofReal_mul, hL x hx]
  have hEq (s : ℂ) (hs : 1/2 < s.re) :
      A s = momentC w s * Pshort S θ s :=
    ContinuedLaplaceAux.halfplane_eq_of_real
      (fun z hz => hA z (by linarith)) hProd hRe hs
  have hDiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ pitch z :=
    ((hA z hz).div (momentC_regular w hw z hz).1 (momentC_regular w hw z hz).2).add
      (Ptail_diff S θ hS hz)
  have hD (z : ℂ) (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-pitch z) z := by
    have he : pitch z = Pfull S θ z := by
      change A z / momentC w z + Ptail S θ z = Pfull S θ z
      rw [hEq z hz, mul_comm (momentC w z),mul_div_cancel_right₀ _
        (momentC_regular w hw z (by linarith)).2, pitch_split S θ hS hz]
    rw [he]
    exact Dsum_deriv S θ hz
  have hBad (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ bad s ∧ bad s ≠ 0 :=
    bad_regular E _ s hs
  obtain ⟨L,hEuler,hLdiff,hLnonzero,hLog⟩ :=
    Conjectures.Bsd.ClosureErContinuedGlue E S bad (Dsum S θ) pitch hS hBad hDiff hD
      (euler_D E S θ hS hN)
  refine ⟨L,hEuler,hLdiff,hLnonzero,?_⟩
  let AR (x : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), Real.exp (-x*t)*K t
  let Z (x : ℝ) : ℝ := (logDeriv bad (1+(x:ℂ))-Ptail S θ (|x|:ℝ)).re
  have hb1 : AnalyticAt ℂ bad 1 ∧ bad 1 ≠ 0 := hBad 1 (by norm_num)
  have ha1 : ContinuousAt (logDeriv bad) 1 :=
    hb1.1.deriv.continuousAt.div hb1.1.continuousAt hb1.2
  have hCx : ContinuousAt (fun x : ℝ => (1:ℂ)+(x:ℂ)) 0 := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => logDeriv bad (1+(x:ℂ))) 0 := by
    apply ContinuousAt.comp (f := (fun x : ℝ => (1:ℂ)+(x:ℂ))) (g := logDeriv bad) _ hCx
    simpa using ha1
  have hZ : ContinuousAt Z 0 :=
    Complex.continuous_re.continuousAt.comp (h1.sub (Ptail_abs_cont S θ hS).continuousAt)
  have hM0 : 0 < momentR w 0 := by
    simp [momentR]
    positivity
  have hID : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (logDeriv L (1+(x:ℂ))).re = Z x - AR x/momentR w x := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
    have hxp : 0<x := hx
    have hxc : 0 < (x:ℂ).re := by simpa using hxp
    rw [hLog (x:ℂ) hxc]
    dsimp only [pitch,Z,AR]
    rw [abs_of_pos hxp, show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x hxp.ne', ← Complex.ofReal_div]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hStrict (c : ℝ) (hc : c < (r:ℝ)) : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      c * momentR w 0 < -x * AR x := by
    let e := (c+(r:ℝ))/2
    have hce : c<e := by dsimp [e]; linarith
    have her : e<(r:ℝ) := by dsimp [e]; linarith
    filter_upwards [hScores e her] with x hx
    rw [show momentR w 0 = w^2 by simp [momentR]]
    calc
      c*w^2 < e*w^2 := mul_lt_mul_of_pos_right hce (by positivity)
      _ ≤ -x*AR x := by dsimp only [AR]; linarith only [hx]
  exact Conjectures.Bsd.PortErLaplaceEstimateTransfer L Z AR (momentR w) r
    hZ (continuous_moment w) hM0 hID hStrict

end ContinuedScoresLocal

open ContinuedScoresLocal in
theorem Conjectures.Bsd.ClosureErCoreContinuedScores : (by
  classical
  exact
    ∀ {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ} {E : WeierstrassCurve ℚ},
      Sᶜ.Finite →
      let logp : Nat.Primes → ℝ := fun p => Real.log (p.val : ℝ)
      let width : ℝ := 1 / 10
      let tent : ℝ → ℝ := fun x => max (width - |x|) 0
      let shift : Nat.Primes × Bool → ℝ := fun q => (if q.2 then 2 else 1) * logp q.1
      let weight : Nat.Primes × Bool → ℝ := fun q => logp q.1 * Real.exp (-shift q / 2)
      let patch : ℝ → Finset (Nat.Primes × Bool) := fun d =>
        (show Set.Finite {q : Nat.Primes × Bool | q.1 ∈ S ∧ |d - shift q| ≤ 1} from by
          have hlog : Set.Finite {p : Nat.Primes | logp p ≤ d + 1} := by
            obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (d + 1))
            refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
            intro p hp
            have hple : (p.val : ℝ) ≤ n := by
              calc
                (p.val : ℝ) = Real.exp (logp p) := (Real.exp_log (by exact_mod_cast p.property.pos)).symm
                _ ≤ Real.exp (d + 1) := Real.exp_le_exp.mpr hp
                _ ≤ n := hn.le
            change p.val ≤ n
            exact_mod_cast hple
          refine (hlog.prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset ?_
          rintro q ⟨hq, hd⟩
          have hq' : logp q.1 ≤ d + 1 := by
            have hd' : shift q ≤ d + 1 := by
              have := (abs_le.mp hd).1
              linarith
            have hle : logp q.1 ≤ shift q := by
              rw [show shift q = (if q.2 then 2 else 1) * logp q.1 from rfl]
              have h0 : 0 ≤ logp q.1 := Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt q.1.property).le)
              exact le_mul_of_one_le_left h0 (by split <;> norm_num)
            linarith [hd']
          exact ⟨hq', trivial⟩).toFinset
      let kernel : (Nat.Primes × Bool → ℝ) → ℝ → ℝ := fun f d =>
        Finset.sum (patch d) (fun q => weight q * tent (d - shift q) * f q)
      let angle : (Nat.Primes → ℝ) → Nat.Primes × Bool → ℝ := fun θ q =>
        (if q.2 then 2 else 1) * θ q.1
      let K : ℝ → ℝ := fun d => kernel (fun q => 2 * Real.cos (angle θ q)) d
      let lap : (ℝ → ℝ) → ℝ → ℝ := fun f σ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-σ * x) * f x
      let polyBound : (ℝ → ℝ) → Prop := fun f =>
        ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n
      let RadialScores : Prop :=
        polyBound K ∧ ∀ c : ℝ, c < (r : ℝ) →
          ∀ᶠ σ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ * lap K σ ≤ -(width ^ 2) * c
      let basePow : Nat.Primes → ℂ → ℂ := fun p s => (p.val : ℂ) ^ (-s)
      let lp : Nat.Primes → Polynomial ℤ := fun p =>
        letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
        (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)
      let den : ℂ → Nat.Primes → ℂ := fun s p => (lp p).eval₂ (Int.castRingHom ℂ) (basePow p s)
      let Nice : Nat.Primes → ℝ → Prop := fun p θp =>
        ∀ s : ℂ, den s p = 1 - ((2 * Real.sqrt p.val * Real.cos θp : ℝ) : ℂ) * basePow p s + (p.val : ℂ) * (basePow p s) ^ 2
      let localFactor : ℂ → Nat.Primes → ℂ := fun s p =>
        letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
        let poly := (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)
        (poly.eval₂ (Int.castRingHom ℂ) (((p.val : ℕ) : ℂ) ^ (-s)))⁻¹
      let Euler : (ℂ → ℂ) → Prop := fun L => ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor s) (L s)
      let Continued : (ℂ → ℂ) → Prop := fun L =>
        Euler L ∧ ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L s
      let Estimate : (ℂ → ℂ) → Prop := fun L =>
        ∀ c : ℝ, c < (r : ℝ) → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c < x * (logDeriv L (1 + (x : ℂ))).re
      RadialScores →
      (∀ p ∈ S, Nice p (θ p)) →
      ∃ L : ℂ → ℂ, Continued L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L) := by
  classical
  intro S θ r E hS logp width tent shift weight patch kernel angle K lap polyBound
    RadialScores basePow lp den Nice localFactor Euler Continued Estimate hScore hNice
  have hwidth : 0 < width := by norm_num [width]
  have htime (q : ShortIdx) : shortTime q = shift q := by
    change ((liftShort q).2.val : ℝ)*plog q.1 = _
    rw [liftShort_val]
    rfl
  have hp (d : ℝ) (q : Nat.Primes × Bool) :
      q ∈ patch d ↔ q.1 ∈ S ∧ |d-shift q| ≤ 1 := by
    dsimp only [patch]
    exact Set.Finite.mem_toFinset _
  let K' (d : ℝ) := ∑ q ∈ patch d, shortCoeff S θ q * tentAt width (d-shortTime q)
  have hK : K = K' := by
    funext d
    change (∑ q ∈ patch d, weight q * tent (d-shift q) * (2*Real.cos (angle θ q))) = _
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqS := ((hp d q).mp hq).1
    have ha : aCoeff S θ (liftShort q) = 2*Real.cos (angle θ q) := by
      have hp' : (liftShort q).1 ∈ S := hqS
      unfold aCoeff
      rw [if_pos hp', liftShort_val]
      rfl
    rw [shortCoeff,ha,htime]
    change (logp q.1*Real.exp (-shift q/2))*tentAt width (d-shift q)*
      (2*Real.cos (angle θ q)) = _
    change (logp q.1*Real.exp (-shift q/2))*tentAt width (d-shift q)*
      (2*Real.cos (angle θ q)) =
      (logp q.1*Real.exp (-shift q/2))*(2*Real.cos (angle θ q))*tentAt width (d-shift q)
    ring
  have hK' : Continuous K' ∧ ∀ s : ℝ, 1<s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K' x) =
        momentR width s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q) := by
    refine patch_laplace (shortCoeff S θ) shortTime width hwidth.le ?_
      (short_summable S θ) patch ?_
    · intro q
      have hl := plog_lower q.1
      have hm : plog q.1 ≤ shortTime q := timeOf_ge (liftShort q)
      have hb : width < Real.log 2 := by dsimp [width]; linarith [Real.log_two_gt_d9]
      exact hb.le.trans (hl.trans hm)
    · intro x q hn
      apply (hp x q).mpr
      have hq : q.1 ∈ S := by
        by_contra hq
        have h' : (liftShort q).1 ∉ S := hq
        simp [shortCoeff,aCoeff,h'] at hn
      refine ⟨hq,?_⟩
      by_contra hn'
      have hz : tentAt width (x-shortTime q) = 0 := by
        rw [tentAt,htime,max_eq_right]
        dsimp [width] at *
        linarith
      exact hn (by rw [hz,mul_zero])
  obtain ⟨L,hEuler,hDiff,hNonzero,hEstimate⟩ :=
    closeScores E S θ r K width hwidth hS
      (fun p hp s => hNice p hp s) (hK.symm ▸ hK'.1)
      hScore.1 (fun s hs => by rw [hK]; exact hK'.2 s hs) hScore.2
  exact ⟨L, ⟨hEuler, fun {s} hs => hDiff s hs⟩, hNonzero,hEstimate⟩
