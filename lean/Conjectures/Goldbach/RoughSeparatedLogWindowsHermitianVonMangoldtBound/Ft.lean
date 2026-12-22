import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Defs
import Conjectures.Goldbach.AlpogeWangPrimeBoxLogWindowPlancherel

-- Fourier comparison and rectangle computations follow AlpogeWangPrimeBoxLogWindowPlancherel,
-- crediting tonymtu, Leiming Fu, subfish-zhou, chiyahoho, Elliot Glazer and Charlie Reams.
noncomputable section
open Finset MeasureTheory FourierTransform Set Filter
open scoped Classical ComplexConjugate ContDiff SchwartzMap Convolution InnerProductSpace
namespace LWin

private lemma pl_ae {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  have cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hi
  refine ae_eq_of_integral_contDiff_smul_eq cont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hc
  have cs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let g : 𝓢(ℝ, ℂ) := cs.toSchwartzMap (by fun_prop)
  have flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  have test : (∫ t : ℝ, g t • 𝓕 f t) = ∫ t : ℝ, 𝓕 g t • f t := by
    have e := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (e := 𝐞) (μ := volume) (ν := volume)
      (f := (g : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
      (by fun_prop) g.integrable hi
    rw [flip] at e
    exact e.symm
  have dist := congrArg (fun D : 𝓢'(ℝ, ℂ) => D g)
    (Lp.fourier_toTemperedDistribution_eq (hm.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at dist
  simp only [Complex.real_smul]
  change (∫ x, g x • 𝓕 f x) = ∫ x, g x • (𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x
  rw [test, ← dist]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]

private lemma l2_mass (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  have e := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at e
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact e.symm

private lemma pl {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖^2) ∧ (∫ x, ‖f x‖^2) = ∫ x, ‖𝓕 f x‖^2 := by
  have h := pl_ae hi hm
  have h' : MemLp (𝓕 f) 2 := (Lp.memLp _).ae_eq h.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable).mp h', ?_⟩
  calc
    _ = ∫ x, ‖(hm.toLp f) x‖^2 :=
      integral_congr_ae (hm.coeFn_toLp.mono fun x hx => by simp only; rw [hx])
    _ = ∫ x, ‖(𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖^2 := by
      rw [l2_mass, l2_mass, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h.mono fun x hx => by simp only; rw [hx])

private noncomputable def osc (t y : ℝ) : ℂ :=
  Complex.exp (↑(-2*Real.pi*(t*y)) * Complex.I)

private noncomputable def box (b : ℝ) : ℝ → ℂ :=
  (Ico (-b) 0).indicator (fun _ => 1)

private lemma ft (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ y, f y * osc t y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, mul_comm, osc, show -2*Real.pi*y*t = -2*Real.pi*(t*y) by ring]

private lemma unit_osc (t y : ℝ) : ‖osc t y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma osc_int {f : ℝ → ℂ} (h : Integrable f) (t : ℝ) :
    Integrable (fun x => f x * osc t x) := by
  refine h.norm.mono' (h.aestronglyMeasurable.mul
    (show Continuous (osc t) from by unfold osc; fun_prop).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, unit_osc, mul_one]

private lemma box_int (b : ℝ) : Integrable (box b) :=
  (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

private lemma arc (x : ℝ) :
    ‖1 - Complex.exp (2 * (x : ℂ) * Complex.I)‖ = 2*|Real.sin x| := by
  have h : (1 - Complex.exp (2*(x:ℂ)*Complex.I))*Complex.I/2 =
      (Real.sin x : ℂ) * Complex.exp ((x:ℂ)*Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, div_mul_eq_mul_div,
      mul_right_comm _ Complex.I, sub_mul _ _ (Complex.exp ((x:ℂ)*Complex.I)), ← Complex.exp_add, ← Complex.exp_add,
      show -(x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 0 by ring, Complex.exp_zero,
      show (x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 2*(x:ℂ)*Complex.I by ring]
  have hn := congrArg norm h
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at hn
  linarith

private lemma box_energy {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ‖𝓕 (box b) t‖^2 =
      if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2 := by
  let c := ↑(-2*Real.pi*t) * Complex.I
  have e : 𝓕 (box b) t = ∫ x in (-b)..0, Complex.exp (c * x) := by
    rw [ft, intervalIntegral.integral_of_le (by linarith : -b ≤ 0),
      ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ico (-b) 0
    · rw [box, indicator_of_mem hx, indicator_of_mem hx, one_mul, osc]
      congr 1
      unfold c
      push_cast
      ring
    · rw [box, indicator_of_notMem hx, zero_mul, indicator_of_notMem hx]
  rw [e]
  split_ifs with ht
  · subst t
    simp [c, intervalIntegral.integral_const, Complex.norm_real, sq_abs]
  · have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    have hd : c * ((-b:ℝ):ℂ) = 2 * ((Real.pi*b*t : ℝ):ℂ) * Complex.I := by
      unfold c
      push_cast
      ring
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      hd, norm_div, arc]
    have hn : ‖c‖ = 2 * |Real.pi*t| := by
      unfold c
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, abs_mul]
      norm_num
    rw [hn, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_pow, sq_abs, sq_abs, div_pow]

private lemma translated (t z b : ℝ) (a : ℂ) :
    𝓕 (fun u => a * box b (u-z)) t = a * osc t z * 𝓕 (box b) t := by
  rw [ft, ft, ← integral_const_mul, ← integral_add_right_eq_self
      (fun u => a * box b (u-z) * osc t u) z]
  apply integral_congr_ae
  filter_upwards with u
  have h : osc t (u+z) = osc t u * osc t z := by
    unfold osc
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [add_sub_cancel_right, h]
  ring

private lemma square_integrable {f : ℝ → ℂ} (hf : Integrable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

private lemma box_lp (b z : ℝ) : MemLp (fun x => box b (x-z)) 2 := by
  apply square_integrable ((box_int b).comp_sub_right z) (C := 1)
  intro x
  by_cases h : x-z ∈ Ico (-b) 0 <;> simp [box, h]

private lemma ft_translate (b u t : ℝ) :
    𝓕 (fun x => box b (x+u)) t = e (t*u) * 𝓕 (box b) t := by
  have h := translated t (-u) b 1
  simp only [one_mul, sub_neg_eq_add] at h
  rw [h]
  congr 1
  unfold osc e
  congr 1
  push_cast
  ring

private lemma spatial {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ x : ℝ, conj (box b x) * box b (x+u)) = ((b * tent 0 b u : ℝ) : ℂ) := by
  have hfun : (fun x : ℝ => conj (box b x) * box b (x+u)) =
      (Ico (max (-b) (-b-u)) (min 0 (-u))).indicator (fun _ => (1 : ℂ)) := by
    funext x
    have hmem : x ∈ Ico (max (-b) (-b-u)) (min 0 (-u)) ↔
        x ∈ Ico (-b) 0 ∧ x+u ∈ Ico (-b) 0 := by
      simp only [Set.mem_Ico, max_le_iff, lt_min_iff]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨h1,h3⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩
    by_cases h1 : x ∈ Ico (-b) 0 <;> by_cases h2 : x+u ∈ Ico (-b) 0 <;>
      simp [box, h1, h2, hmem]
  rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]
  simp only [Complex.real_smul, mul_one]
  congr 1
  unfold tent
  rw [sub_zero, mul_max_of_nonneg _ _ hb.le, mul_zero]
  have h : b * (1 - |u| / b) = b - |u| := by field_simp
  rw [h]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, max_eq_left (by linarith : -b-u ≤ -b),
      min_eq_right (by linarith : -u ≤ 0)]
    rw [max_comm]
    congr 1
    ring
  · rw [abs_of_neg (lt_of_not_ge hu), max_eq_right (by linarith : -b ≤ -b-u),
      min_eq_left (by linarith : 0 ≤ -u)]
    rw [max_comm]
    congr 1
    ring

theorem kernel {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Integrable (fun s => (K b s : ℂ) * e (s*u)) ∧
    (∫ s : ℝ, (K b s : ℂ) * e (s*u)) = ((b * tent 0 b u : ℝ) : ℂ) := by
  let f := box b
  let g := fun x => box b (x+u)
  have hf : Integrable f := box_int b
  have hg : Integrable g := by simpa [g, sub_neg_eq_add] using (box_int b).comp_sub_right (-u)
  have hmf : MemLp f 2 := by simpa [f] using box_lp b 0
  have hmg : MemLp g 2 := by simpa [g, sub_neg_eq_add] using box_lp b (-u)
  have hspec (s : ℝ) : conj (𝓕 f s) * 𝓕 g s = (K b s : ℂ) * e (s*u) := by
    change conj (𝓕 (box b) s) * 𝓕 (fun x => box b (x+u)) s = _
    rw [ft_translate]
    calc
      _ = (conj (𝓕 (box b) s) * 𝓕 (box b) s) * e (s*u) := by ring
      _ = _ := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, box_energy hb.le]
        rfl
  have hi : Integrable (fun s => (K b s : ℂ) * e (s*u)) := by
    refine (pl hf hmf).1.mono' ?_ ?_
    · apply AEStronglyMeasurable.mul
      · have hk : Measurable (K b) := by
          unfold K
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        exact (Complex.continuous_ofReal.measurable.comp hk).aestronglyMeasurable
      · exact (show Continuous (fun s => e (s*u)) by unfold e; fun_prop).aestronglyMeasurable
    · filter_upwards with s
      rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_nn ..)]
      exact le_of_eq (box_energy hb.le s).symm
  refine ⟨hi, ?_⟩
  have he := Lp.inner_fourier_eq (hmf.toLp f) (hmg.toLp g)
  rw [L2.inner_def, L2.inner_def] at he
  simp only [RCLike.inner_apply'] at he
  have h1 : (∫ s : ℝ, conj (𝓕 f s) * 𝓕 g s) =
      ∫ s : ℝ, conj ((𝓕 (hmf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) s) * (𝓕 (hmg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) s := by
    apply integral_congr_ae
    filter_upwards [pl_ae hf hmf, pl_ae hg hmg] with s hfs hgs
    rw [hfs,hgs]
  have h2 : (∫ s : ℝ, conj ((hmf.toLp f) s) * (hmg.toLp g) s) =
      ∫ s : ℝ, conj (f s) * g s := by
    apply integral_congr_ae
    filter_upwards [hmf.coeFn_toLp, hmg.coeFn_toLp] with s hfs hgs
    rw [hfs,hgs]
  rw [← h1, h2] at he
  simp_rw [hspec] at he
  rw [he]
  exact spatial hb u

end LWin
