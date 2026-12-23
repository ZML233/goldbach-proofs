import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor001
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor006

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.SmoothingKernel =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/SmoothingKernel.lean to the community modules.


namespace AllScalesEPSElliott

open MeasureTheory Real Complex Filter
open scoped FourierTransform SchwartzMap

/-- One even cutoff that is exactly one on the required inner interval. -/
theorem exists_eps_cutoff : ∃ η : 𝓢(ℝ, ℂ), Function.Even (η : ℝ → ℂ) ∧
    (∀ t : ℝ, |t| ≤ 1 → η t = 1) ∧ (∀ t : ℝ, 2 < |t| → η t = 0) ∧
    (∀ t : ℝ, η t = ((η t).re : ℂ)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hcompact : HasCompactSupport (fun x : ℝ ↦ ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp)
  let η := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨η, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · change ((b (-t) : ℝ) : ℂ) = b t
    rw [b.neg]
  · change ((b t : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    simpa [b, Metric.mem_closedBall, Real.dist_eq] using ht
  · change ((b t : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    simpa [b, Real.dist_eq] using ht.le
  · rfl

/-- Fourier cutoff kernel in cycles per unit, sampled on the rescaled lattice. -/
noncomputable def smoothingKernel (η : 𝓢(ℝ, ℂ)) (R : ℝ) (x : ℝ) : ℂ :=
  (R : ℂ)⁻¹ * (𝓕 η) (x/R)

theorem smoothingKernel_eq_angular (η : 𝓢(ℝ, ℂ)) (R x : ℝ) :
    smoothingKernel η R x = (1/(R:ℂ)) * angularFourier η (2*π*x/R) := by
  rw [smoothingKernel, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    one_div, angularFourier]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, mul_comm]
  congr 3
  push_cast
  ring

theorem smoothingKernel_normalized (η : 𝓢(ℝ, ℂ)) (hzero : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) {R : ℝ} (hR : 2 < R) :
    (∑' j : ℤ, smoothingKernel η R j) = 1 := by
  simpa only [smoothingKernel_eq_angular] using fourier_cutoff_poisson η hzero hsupp hR

/-- A positive integrable majorant on the rescaled lattice. -/
noncomputable def latticeEnvelope (R : ℝ) (j : ℤ) : ℝ := R/(R+|(j : ℝ)|)^2

theorem latticeEnvelope_bound {R : ℝ} (hR : 1 ≤ R) :
    Summable (latticeEnvelope R) ∧ (∑' j : ℤ, latticeEnvelope R j) ≤ 4 := by
  have hp : 0 < R := by linarith
  let a (n : ℕ) := R/(R+n)^2
  let b (n : ℕ) := 2*R/(R+n)
  have hstep (n : ℕ) : a n ≤ b n - b (n+1) := by
    dsimp [a,b]; push_cast
    field_simp
    nlinarith only [hR, Nat.cast_nonneg (α:=ℝ) n]
  have hb (N : ℕ) : ∑ n ∈ Finset.range N, a n ≤ 2 := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (b n - b (n+1)) := Finset.sum_le_sum (fun i _ ↦ hstep i)
      _ = b 0 - b N := Finset.sum_range_sub' b N
      _ ≤ _ := by dsimp [b]; simp [hp.ne']; positivity
  have hnon (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hs := summable_of_sum_range_le hnon hb
  have hsum := Real.tsum_le_of_sum_range_le hnon hb
  have h₁ (n : ℕ) : latticeEnvelope R n = a n := by simp [a,latticeEnvelope]
  have h₂ (n : ℕ) : latticeEnvelope R (-(n:ℤ)) = a n := by simp [a,latticeEnvelope]
  have sp : Summable (fun n : ℕ ↦ latticeEnvelope R n) := by simpa only [h₁] using hs
  have sn : Summable (fun n : ℕ ↦ latticeEnvelope R (-n)) := by simpa only [h₂] using hs
  refine ⟨sp.of_nat_of_neg sn, ?_⟩
  rw [sp.tsum_of_nat_of_neg sn]
  simp only [h₁,h₂]
  have hz : 0 ≤ latticeEnvelope R 0 := by dsimp [latticeEnvelope]; positivity
  linarith only [hz, hsum]

private theorem envelope_scale {R : ℝ} (hR : 0 < R) (j : ℤ) :
    latticeEnvelope R j = R⁻¹ / (1 + |(j:ℝ)/R|)^2 := by
  rw [latticeEnvelope, abs_div, abs_of_pos hR]
  field_simp [hR.ne']

/-- Absolute zeroth and first moments of the kernel are controlled by one
summable envelope, with constants independent of the scale R. -/
theorem smoothingKernel_weight (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R → ∀ j : ℤ,
      ‖smoothingKernel η R j‖ * (1 + |(j:ℝ)/R|) ≤ K * latticeEnvelope R j := by
  let F := 𝓕 η
  let K := 2^(3:ℕ) * (Finset.Iic (3,0)).sup (fun k ↦ SchwartzMap.seminorm ℝ k.1 k.2) F
  have HK (t : ℝ) : (1 + |t|)^3 * ‖F t‖ ≤ K := by
    simpa [K,Real.norm_eq_abs] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(3,0)) le_rfl le_rfl F t
  refine ⟨K, (mul_nonneg (by positivity) (norm_nonneg _)).trans (HK 0), ?_⟩
  intro R hR j
  rw [smoothingKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    envelope_scale hR]
  let v := 1 + |(j:ℝ)/R|
  have hv : 0 < v := by dsimp [v]; positivity
  change R⁻¹*‖F _‖*v ≤ K*(R⁻¹/v^2)
  rw [mul_assoc, show K*(R⁻¹/v^2) = R⁻¹*(K/v^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hR).le
  rw [le_div_iff₀ (sq_pos_of_pos hv)]
  calc _ = v^3*‖F ((j:ℝ)/R)‖ := by ring
       _ ≤ _ := HK _

/-- The mean-value bound is valid for shifts chosen separately at every
integer, with no independence between the shift and the prime-factor count. -/
theorem smoothingKernel_perturb (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R → ∀ (j : ℤ) (h : ℝ), |h/R| ≤ 1 →
      ‖smoothingKernel η R (j+h) - smoothingKernel η R j‖ ≤
        K * |h/R| * latticeEnvelope R j := by
  obtain ⟨K,hK,H⟩ := schwartz_shift_bound (𝓕 η) 2
  refine ⟨K,hK,?_⟩
  intro R hR j h hh
  rw [smoothingKernel, smoothingKernel, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR, add_div, envelope_scale hR]
  apply (mul_le_mul_of_nonneg_left (H ((j:ℝ)/R) (h/R) hh) (inv_pos.mpr hR).le).trans_eq
  ring

end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.SmoothedModel =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/SmoothedModel.lean to the community modules.


namespace AllScalesEPSElliott

open Real MeasureTheory Filter
open scoped FourierTransform SchwartzMap

noncomputable def latticeGaussianMass (U x : ℝ) : ℝ :=
  exp (-x^2/(4*U)) / (2*sqrt (π*U))

private theorem gaussian_lipschitz {U : ℝ} (hU : 0 < U) (x y : ℝ) :
    |latticeGaussianMass U x - latticeGaussianMass U y| ≤ |x-y|/U := by
  let f (z : ℝ) := exp (-z^2/4)
  have hf (z : ℝ) : HasDerivAt f (-(z/2) * exp (-z^2/4)) z := by
    have hh : HasDerivAt (fun u : ℝ ↦ -u^2 / 4) (-(z/2)) z := by
      convert ((hasDerivAt_pow 2 z).neg.div_const 4) using 1; simp; ring
    simpa only [f, mul_comm] using hh.exp
  have hB (z : ℝ) : ‖deriv f z‖ ≤ 1 := by
    rw [(hf z).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _),
      show -z^2/4 = -(z^2/4) by ring, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have H := Real.add_one_le_exp (z^2/4)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|z|/2 - 1), sq_abs z]
  let s := sqrt U
  have hs : 0 < s := sqrt_pos.mpr hU
  have hs2 : s^2 = U := sq_sqrt hU.le
  have H := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hf z).differentiableAt) (fun z _ ↦ hB z) (Set.mem_univ (y/s)) (Set.mem_univ (x/s))
  simp only [one_mul, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hs] at H
  have he (z : ℝ) : latticeGaussianMass U z = f (z/s)/(2*sqrt π*s) := by
    rw [latticeGaussianMass, sqrt_mul pi_nonneg]
    change exp (-z^2/(4*U))/(2*(sqrt π*s)) = f _/_
    unfold f
    rw [← hs2, show -z^2/(4*s^2) = -(z/s)^2/4 by ring]; ring
  rw [he x, he y, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*sqrt π*s)]
  apply (div_le_div_of_nonneg_right H (by positivity)).trans
  have hπ : 1 ≤ 2*sqrt π := by nlinarith [Real.sq_sqrt pi_nonneg,Real.sqrt_nonneg π,pi_gt_three]
  rw [div_div, div_le_div_iff₀ (by positivity) hU, ← hs2]
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (x-y)) (sq_nonneg s)) (sub_nonneg.mpr hπ)]

/-- Discrete expectation written in displacement coordinates. -/
noncomputable def smoothedPointMass (M : Measure ℤ) (η : 𝓢(ℝ, ℂ)) (R : ℝ) (m : ℤ) : ℂ :=
  ∑' j : ℤ, (M.real {m+j} : ℂ) * smoothingKernel η R j

/-- Poisson normalization and the first absolute moment of the kernel
turn a uniform point-mass estimate into a uniform smoothed estimate. -/
theorem smoothed_lattice_gaussian_error (η : 𝓢(ℝ, ℂ)) (h0 : η 0 = 1)
    (hsupp : ∀ x : ℝ, 2 < |x| → η x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Measure ℤ) {U R δ : ℝ}, 0 < U → 2 < R → 0 ≤ δ →
      (∀ n : ℤ, |M.real {n} - latticeGaussianMass U n| ≤ δ) → ∀ m : ℤ,
      ‖smoothedPointMass M η R m - (latticeGaussianMass U m : ℂ)‖ ≤ K*(δ+R/U) := by
  obtain ⟨K,hK,hker⟩ := smoothingKernel_weight η
  refine ⟨4*K, by positivity, ?_⟩
  intro M U R δ hU hR hδ hloc m
  have hp : 0 < R := by linarith
  obtain ⟨hE,hsum⟩ := latticeEnvelope_bound (by linarith : 1 ≤ R)
  let g := latticeGaussianMass U (m:ℝ)
  let f (j : ℤ) := ((M.real {m+j} : ℂ) - g) * smoothingKernel η R j
  have hsv (j : ℤ) : ‖smoothingKernel η R j‖ ≤ K*latticeEnvelope R j := by
    exact (le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg ((j:ℝ)/R)])).trans
      (hker hp j)
  have hsk : Summable (fun j : ℤ ↦ smoothingKernel η R j) := .of_norm_bounded (hE.mul_left K) hsv
  have herr (j : ℤ) : ‖f j‖ ≤ (K*(δ+R/U))*latticeEnvelope R j := by
    have hg := gaussian_lipschitz hU ((m:ℝ)+j) m
    simp only [add_sub_cancel_left] at hg
    have he := (abs_sub_le (M.real {m+j}) (latticeGaussianMass U (m+j)) g).trans
      (add_le_add (by exact_mod_cast hloc (m+j)) hg)
    have hB : δ+|(j:ℝ)|/U ≤ (δ+R/U)*(1+|(j:ℝ)/R|) := by
      rw [abs_div, abs_of_pos hp]
      field_simp [hU.ne',hp.ne']
      nlinarith only [mul_nonneg (mul_nonneg hU.le hδ) (abs_nonneg (j:ℝ)), sq_nonneg R]
    dsimp only [f]
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((δ+R/U)*(1+|(j:ℝ)/R|))*‖smoothingKernel η R j‖ :=
        mul_le_mul_of_nonneg_right (he.trans hB) (norm_nonneg _)
      _ = (δ+R/U)*(‖smoothingKernel η R j‖*(1+|(j:ℝ)/R|)) := by ring
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_left (hker hp j) (show 0 ≤ δ+R/U by positivity)).trans_eq (by ring)
  let C := K*(δ+R/U)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsf : Summable f := .of_norm_bounded (hE.mul_left C) herr
  have hsg := hsk.mul_left (g : ℂ)
  have hde : smoothedPointMass M η R m = (∑' j, f j) + g := by
    rw [smoothedPointMass, ← mul_one (g : ℂ), ← smoothingKernel_normalized η h0 hsupp hR,
      ← tsum_mul_left, ← hsf.tsum_add hsg]
    apply tsum_congr
    intro j
    dsimp [f]; ring
  rw [hde, add_sub_cancel_right]
  calc
    _ ≤ ∑' j, ‖f j‖ := norm_tsum_le_tsum_norm hsf.norm
    _ ≤ ∑' j, C*latticeEnvelope R j := hsf.norm.tsum_le_tsum herr (hE.mul_left C)
    _ ≤ _ := by rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by dsimp [C]; ring)

/-- A concentration estimate for the actual marginal law of the band suffices
to average the Schwartz bound, regardless of dependence on the perturbation. -/
theorem averaged_smoothing_perturbation (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (j : Ω → ℤ) (h : Ω → ℝ), Measurable j → Measurable h → ∀ {R ε B : ℝ}, 1 ≤ R → 0 ≤ ε →
      ε ≤ 1 → 0 ≤ B → (∀ᵐ ω ∂μ, |h ω/R| ≤ ε) →
      (∀ b : ℤ, (μ.map j).real {b} ≤ B) →
      (∫ ω, ‖smoothingKernel η R ((j ω : ℝ)+h ω) - smoothingKernel η R (j ω)‖ ∂μ) ≤ K*ε*B := by
  obtain ⟨K,hK,H⟩ := smoothingKernel_perturb η
  refine ⟨4*K, by positivity, ?_⟩
  intro Ω _ μ _ j h hj hhm R ε B hR hε hε1 hB hh hm
  have hp : 0 < R := by linarith
  have hE0 (n : ℤ) : 0 ≤ latticeEnvelope R n := by dsimp [latticeEnvelope]; positivity
  have hE1 (n : ℤ) : latticeEnvelope R n ≤ 1 := by
    rw [latticeEnvelope, div_le_one (by positivity)]
    have hg := mul_self_le_mul_self hp.le (le_add_of_nonneg_right (abs_nonneg (n:ℝ)))
    nlinarith only [hg, mul_nonneg hp.le (sub_nonneg.mpr hR)]
  have hE := latticeEnvelope_bound hR
  have hint : Integrable (latticeEnvelope R) (μ.map j) := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun n ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hE0 n)] using hE1 n)
  have Havg : (∫ n, latticeEnvelope R n ∂μ.map j) ≤ 4*B := by
    rw [integral_countable hint]
    simp only [smul_eq_mul]
    have hpoint (n : ℤ) := mul_le_mul_of_nonneg_right (hm n) (hE0 n)
    have hpos (n : ℤ) := mul_nonneg (@measureReal_nonneg ℤ _ (μ.map j) {n}) (hE0 n)
    have hss := (hE.1.mul_left B).of_nonneg_of_le hpos hpoint
    apply (hss.tsum_le_tsum hpoint (hE.1.mul_left B)).trans
    rw [tsum_mul_left, mul_comm 4]; exact mul_le_mul_of_nonneg_left hE.2 hB
  calc
    _ ≤ ∫ ω, (K*ε)*latticeEnvelope R (j ω) ∂μ := by
      have hmaj := (hint.comp_measurable hj).const_mul (K*ε)
      have hpoint : ∀ᵐ ω ∂μ, ‖smoothingKernel η R ((j ω : ℝ)+h ω) - smoothingKernel η R (j ω)‖ ≤
          K*ε*latticeEnvelope R (j ω) := by
        filter_upwards [hh] with ω hw
        exact (H hp (j ω) (h ω) (hw.trans hε1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK) (hE0 _))
      have hjr : Measurable (fun ω ↦ (j ω : ℝ)) := (measurable_of_countable _).comp hj
      have hl := hmaj.mono' (f := fun ω ↦ smoothingKernel η R ((j ω : ℝ)+h ω) -
        smoothingKernel η R (j ω)) (by unfold smoothingKernel; fun_prop) hpoint
      exact integral_mono_ae hl.norm hmaj hpoint
    _ ≤ _ := by
      rw [integral_const_mul, ← integral_map hj.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      exact (mul_le_mul_of_nonneg_left Havg (mul_nonneg hK hε)).trans_eq (by ring)

/-- The smoothed lattice sum equals the actual low-frequency Fourier integral.
The target displacement only contributes a unit phase. -/
theorem smoothedPointMass_fourier (M : Measure ℤ) [IsFiniteMeasure M] (η : 𝓢(ℝ, ℂ))
    (heven : Function.Even (η : ℝ → ℂ)) {R : ℝ} (hR : 0 < R) (m : ℤ) :
    smoothedPointMass M η R m = ∫ a : ℝ, η (R*a) * additiveChar a (-m) *
      charFun (M.map ((↑) : ℤ → ℝ)) (2*π*a) := by
  let F (j : ℤ) (a : ℝ) := η (R*a) * additiveChar a (j-m)
  have hunit (α : ℝ) (q : ℤ) : ‖additiveChar α q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hInt : Integrable (Function.uncurry F) (M.prod volume) := by
    apply ((η.integrable.comp_mul_left' hR.ne').comp_snd M).norm.mono'
    · have hj : Measurable (fun j : ℤ ↦ (j-m : ℤ)) := measurable_of_countable _
      have hc : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
      have hb : Measurable (fun u : ℤ × ℝ ↦ ((u.1 - m : ℤ) : ℝ)) := hc.comp (hj.comp measurable_fst)
      dsimp [Function.uncurry, F, additiveChar]
      fun_prop
    · filter_upwards with u
      simp [Function.uncurry, F, hunit]
  have hK (n : ℤ) : (∫ a : ℝ, F n a) = smoothingKernel η R (n-m) := by
    rw [smoothingKernel_eq_angular]
    have H := fourier_cutoff_integral η heven hR (n-m)
    dsimp [F,additiveChar]
    push_cast at H ⊢
    convert H using 1
    apply integral_congr_ae
    filter_upwards with a
    congr 3
    ring
  have hunt : Integrable (fun n : ℤ ↦ smoothingKernel η R (n-m)) M := by
    simp_rw [← hK]
    exact hInt.integral_prod_left
  calc
    _ = ∫ n : ℤ, smoothingKernel η R (n-m) ∂M := by
      rw [integral_countable hunt, smoothedPointMass]
      have H := (Equiv.addLeft m).tsum_eq (fun n : ℤ ↦ M.real {n} • smoothingKernel η R (n-m))
      simpa [Complex.real_smul, smul_eq_mul] using H
    _ = ∫ n : ℤ, ∫ a : ℝ, F n a ∂volume ∂M := by simp only [hK]
    _ = ∫ a : ℝ, ∫ n : ℤ, F n a ∂M ∂volume := integral_integral_swap hInt
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with n
      dsimp [F,additiveChar]
      rw [mul_assoc (η _), ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Actual cutoff and prime-band specialization of smoothing and of the large
prime perturbation estimate. A shift may depend on the entire sample. -/
theorem smoothed_independent_band (hM : MertensInput) (η : 𝓢(ℝ, ℂ)) (h0 : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, sqrt X/2 ≤ x → x ≤ X →
      let U := log (log X)
      let R := U^(1/4 : ℝ)
      ∀ w : ℝ, w ≤ U → ∀ (mode : PrimeCountMode) (m : ℤ),
      let S := modelPrimeBand w (lowPrimeCutoff x U)
      let M := primeModelSum mode (fun p : S ↦ (p : ℕ))
      ‖smoothedPointMass M η R m - (latticeGaussianMass U m : ℂ)‖ ≤ K*R/U ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (j : Ω → ℤ) (h : Ω → ℝ), Measurable j → Measurable h →
        (∀ b : ℤ, (μ.map j).real {b} ≤ M.real {m+b}) →
        (∀ᵐ ω ∂μ, |h ω| ≤ 10*sqrt R) →
        (∫ ω, ‖smoothingKernel η R ((j ω : ℝ)+h ω) - smoothingKernel η R (j ω)‖ ∂μ)
          ≤ K/(sqrt R * sqrt U) := by
  obtain ⟨C,hC,hllt⟩ := independent_band_local_limit hM
  obtain ⟨A,hA,hsm⟩ := smoothed_lattice_gaussian_error η h0 hsupp
  obtain ⟨D,hD,hper⟩ := averaged_smoothing_perturbation η
  let K := (A+10*D)*(C+1)+1
  have hKC : A*(C+1) ≤ K := by dsimp [K]; nlinarith only [hD, mul_nonneg hD hC.le]
  have hKD : 10*D*(C+1) ≤ K := by dsimp [K]; nlinarith only [hA, mul_nonneg hA hC.le]
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hUtop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hRtop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hUtop
  filter_upwards [hllt, hUtop.eventually_ge_atTop 1, hRtop.eventually_ge_atTop 100] with X H hu hr
  intro x hx hx' U R w hw mode m S M
  change 1 ≤ U at hu
  change 100 ≤ R at hr
  have hU : 0 < U := by linarith
  have hR : 0 < R := by linarith
  have hloc (n : ℤ) : |M.real {n} - latticeGaussianMass U n| ≤ C/U := H x hx hx' w hw mode n
  constructor
  · apply (hsm M hU (by linarith) (by positivity) hloc m).trans
    rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hU]
    nlinarith only [mul_le_mul_of_nonneg_right hKC hR.le,
      mul_nonneg (mul_nonneg hA hC.le) (show 0 ≤ R-1 by linarith)]
  · intro Ω _ μ _ j h hj hhm hmass hshift
    let s := sqrt U
    let r := sqrt R
    have hs : 0 < s := sqrt_pos.mpr hU
    have hs1 : 1 ≤ s := by simpa [s] using sqrt_le_sqrt hu
    have hr10 : 10 ≤ r := by rw [show r=sqrt R from rfl, Real.le_sqrt (by norm_num) hR.le]; linarith
    have hrr : r^2=R := sq_sqrt hR.le
    have hss : s^2=U := sq_sqrt hU.le
    have hMB (n : ℤ) : M.real {n} ≤ (C+1)/s := by
      have hE : exp (-((n:ℝ)^2)/(4*U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpi : 1 ≤ 2*sqrt π := by nlinarith [Real.sq_sqrt pi_nonneg,Real.sqrt_nonneg π,pi_gt_three]
      have hG : latticeGaussianMass U n ≤ 1/s := by
        rw [latticeGaussianMass, sqrt_mul pi_nonneg]
        change _/(2*(sqrt π*s)) ≤ 1/s
        rw [div_le_div_iff₀ (by positivity) hs]
        nlinarith only [mul_le_mul_of_nonneg_right hpi hs.le, mul_le_mul_of_nonneg_right hE hs.le]
      have hsmall : C/U ≤ C/s := by
        apply div_le_div_of_nonneg_left hC.le hs
        nlinarith only [hss,mul_nonneg hs.le (sub_nonneg.mpr hs1)]
      linarith only [(abs_le.mp (hloc n)).2,hG,hsmall,show (C+1)/s=C/s+1/s by ring]
    have hε : 10/r ≤ 1 := (div_le_one (by linarith)).mpr hr10
    have havg := hper μ j h hj hhm (R:=R) (by linarith) (by positivity : 0 ≤ 10/r)
      hε (by positivity : 0 ≤ (C+1)/s) (by
        filter_upwards [hshift] with ω hω
        rw [abs_div,abs_of_pos hR,le_div_iff₀ (by linarith : 0 < r), div_mul_eq_mul_div,
          div_le_iff₀ hR]
        nlinarith only [mul_le_mul_of_nonneg_right hω (show 0 ≤ r by linarith), hrr])
      (fun n ↦ (hmass n).trans (hMB _))
    apply havg.trans
    change D*(10/r)*((C+1)/s) ≤ K/(r*s)
    rw [show D*(10/r)*((C+1)/s) = (10*D*(C+1))/(r*s) by ring]
    exact div_le_div_of_nonneg_right hKD (by positivity)

end AllScalesEPSElliott
