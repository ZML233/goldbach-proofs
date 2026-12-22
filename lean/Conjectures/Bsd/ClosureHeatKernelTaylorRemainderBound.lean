import Mathlib
open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology

theorem Conjectures.Bsd.ClosureHeatKernelTaylorRemainderBound : (by classical exact ∀ {s : ℝ}, 0 < s → ∀ (x t u : ℝ), t^2 + s^2 = u^2 →
        |(Real.sqrt (∫ z, (max (u*z+x) 0)^2 ∂(ProbabilityTheory.gaussianReal 0 1)))^2
          - (Real.sqrt (∫ z, (max (s*z+x) 0)^2 ∂(ProbabilityTheory.gaussianReal 0 1)))^2
          - ((ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (-x/s))) * t^2|
        ≤ (2 * ∫ z, |z|^3 ∂(ProbabilityTheory.gaussianReal 0 1)) * (|t|/s) * t^2) := by
  classical
  intro s hs x t u htu
  let ν := gaussianReal 0 1
  let p := gaussianPDFReal 0 1
  let a := -x/s
  let F (v z : ℝ) := max (v*z+x) 0
  have hp (z : ℝ) : HasDerivAt p (-z*p z) z := by
    unfold p
    simp only [gaussianPDFReal_def, sub_zero,NNReal.coe_one,mul_one]
    convert (((((hasDerivAt_id' z).pow 2).neg).div_const 2).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1 <;> simp only [Pi.neg_apply,Pi.pow_apply] <;> ring
  have leq (v w : ℝ) : 0 ≤ max (v+w) 0 ^ 2 - max v 0 ^ 2 - 2 * w * max v 0 ∧
      max (v+w) 0 ^ 2 - max v 0 ^ 2 - 2 * w * max v 0 ≤ w^2 := by
    rcases le_total 0 v with hv|hv
    · rw [max_eq_left hv]
      rcases le_total 0 (v+w) with hh|hh
      · rw [max_eq_left hh];constructor <;> nlinarith [sq_nonneg w]
      · rw [max_eq_right hh];constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hv hh,sq_nonneg (v+w)]
    · rw [max_eq_right hv]
      rcases le_total 0 (v+w) with hh|hh
      · rw [max_eq_left hh];constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hv hh,sq_nonneg (v+w)]
      · rw [max_eq_right hh];constructor <;> nlinarith [sq_nonneg w]
  have hz : MemLp (fun z : ℝ => z) 2 ν := memLp_id_gaussianReal' _ (by simp)
  have hm (v : ℝ) : MemLp (F v) 2 ν := ((hz.const_mul v).add (memLp_const x)).pos_part
  have h2 : (∫ z : ℝ, z^2 ∂ν) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [ν] using h
  have h3 : 1 ≤ ∫ z : ℝ, |z|^3 ∂ν := by
    have h3i : Integrable (fun z : ℝ => |z|^3) ν := by
      simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ:=0) (v:=1) (↑(3:ℕ)) (by simp)).integrable_norm_pow (p:=3) (by decide)
    have hq : (∫ z : ℝ, 3 * z^2 ∂ν) ≤ ∫ z : ℝ, 2 * |z|^3 + 1 ∂ν := by
      apply integral_mono (hz.integrable_sq.const_mul 3) ((h3i.const_mul 2).add (integrable_const 1))
      intro z
      change 3 * z^2 ≤ 2 * |z|^3 + 1
      rw [← sq_abs z]
      nlinarith [mul_nonneg (sq_nonneg (|z|-1)) (by positivity : 0 ≤ 2*|z|+1)]
    rw [integral_const_mul, integral_add (h3i.const_mul 2) (integrable_const 1),integral_const_mul,h2] at hq
    simp only [integral_const,probReal_univ,smul_eq_mul] at hq
    linarith
  have hpdf (g : ℝ → ℝ) (hg : Integrable g ν) : Integrable (fun z => p z * g z) := by
    rw [show ν = _ from gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1:NNReal) ≠ 0)] at hg
    simpa [p,toReal_gaussianPDF] using (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hg
  have hstein : (∫ z, z * F s z ∂ν) = s * ν.real (Ici a) := by
    let g := fun z => p z * (s*z+x)
    let dg := fun z => s*p z - p z * (z * (s*z+x))
    have hd (z : ℝ) : HasDerivAt g (dg z) z := by
      unfold g dg
      convert (hp z).mul (((hasDerivAt_id' z).const_mul s).add_const x) using 1 <;> ring
    have haff : MemLp (fun z => s*z+x) 2 ν := (hz.const_mul s).add (memLp_const x)
    have hgi : Integrable g := hpdf _ (haff.integrable (by norm_num))
    have hmul : Integrable (fun z => p z * (z * (s*z+x))) :=
      hpdf (fun z => z * (s*z+x)) (hz.integrable_mul haff)
    have hpi : Integrable p := integrable_gaussianPDFReal _ _
    have hdgi : Integrable dg := (hpi.const_mul s).sub hmul
    have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=a) (fun z _ => hd z)
      hdgi.integrableOn hgi.integrableOn
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=a) (fun z _ => hd z) hdgi.integrableOn ht
    have hga : g a = 0 := by
      have hax : s*a+x = 0 := by unfold a;field_simp;ring
      simp [g,hax]
    rw [hga,sub_zero,← integral_Ici_eq_integral_Ioi] at hi
    unfold dg at hi
    rw [integral_sub (hpi.const_mul s).integrableOn hmul.integrableOn,integral_const_mul] at hi
    unfold ν
    rw [integral_gaussianReal_eq_integral_smul (by simp),measureReal_def,gaussianReal_apply_eq_integral 0 (by simp),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    change (∫ z, p z * (z * F s z)) = s * ∫ z in Ici a, p z
    rw [sub_eq_zero.mp hi]
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz' : z ∈ Ici a
      · rw [indicator_of_mem hz']
        have hzx : -x ≤ z*s := (div_le_iff₀ hs).mp hz'
        simp [F,max_eq_left (by nlinarith : 0 ≤ s*z+x)]
      · rw [indicator_of_notMem hz']
        have hzx : z*s < -x := (lt_div_iff₀ hs).mp (lt_of_not_ge hz')
        simp [F,max_eq_right (by nlinarith : s*z+x ≤ 0)]
  let v := |u|
  let d := v-s
  let G (r : ℝ) := ∫ z, (F r z)^2 ∂ν
  let P := ν.real (Ici a)
  have hsym : G u = G v := by
    rcases le_total 0 u with hu|hu
    · simp [v,abs_of_nonneg hu]
    have hn : ν.map (fun z : ℝ => -z) = ν := by simp [ν,gaussianReal_map_neg]
    have h := integral_map (μ := ν) (φ := fun z : ℝ => -z)
      (f := fun z => (F u z)^2) (by fun_prop) (by unfold F; fun_prop)
    rw [hn] at h
    simpa [G,F,v,abs_of_nonpos hu] using h
  have hvs : v^2 = t^2 + s^2 := (sq_abs u).trans htu.symm
  have hd : 0 ≤ d := sub_nonneg.mpr (by nlinarith [show 0 ≤ v from abs_nonneg u,sq_nonneg t])
  have htd : t^2 = 2*d*s + d^2 := by unfold d;nlinarith
  have hdt : d ≤ |t| := by nlinarith [sq_abs t,abs_nonneg t]
  have hratio : d^2 ≤ |t| / s * t^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    have hf : d*s ≤ t^2 := by nlinarith
    nlinarith [mul_le_mul hdt hf (mul_nonneg hd hs.le) (abs_nonneg t)]
  have hp0 : 0 ≤ P := measureReal_nonneg
  have hp1 : P ≤ 1 := by simpa [P] using measureReal_mono (μ := ν) (subset_univ (Ici a))
  let R := fun z => (F v z)^2 - (F s z)^2 - (2*d)*(z*F s z)
  have hr (z : ℝ) : 0 ≤ R z ∧ R z ≤ d^2 * z^2 := by
    have h := leq (s*z+x) (d*z)
    rw [show s*z+x+d*z=v*z+x by unfold d;ring,mul_pow,show 2*(d*z)*max (s*z+x) 0 = 2*d*(z*F s z) by unfold F;ring] at h
    exact h
  have hlin : Integrable (fun z => 2*d*(z*F s z)) ν :=
    (hz.integrable_mul (hm s)).const_mul _
  have hri : Integrable R ν := ((hm v).integrable_sq.sub (hm s).integrable_sq).sub hlin
  have heq : (∫ z, R z ∂ν) = G v - G s - 2*d*(s*P) := by
    unfold R
    have hdif : Integrable (fun z => (F v z)^2 - (F s z)^2) ν := (hm v).integrable_sq.sub (hm s).integrable_sq
    rw [integral_sub hdif hlin,
      integral_sub (hm v).integrable_sq (hm s).integrable_sq,integral_const_mul,hstein]
    <;> rfl
  have hl := integral_nonneg (μ:=ν) (f:=R) (fun z => (hr z).1)
  have hu := integral_mono hri (hz.integrable_sq.const_mul (d^2)) (fun z => (hr z).2)
  rw [heq] at hl
  rw [heq, integral_const_mul,h2] at hu
  change |(Real.sqrt (G u))^2 - (Real.sqrt (G s))^2 - P*t^2| ≤ _
  have hn (r : ℝ) : 0 ≤ G r := integral_nonneg fun z => sq_nonneg _
  rw [Real.sq_sqrt (hn u),Real.sq_sqrt (hn s),hsym]
  refine le_trans ?_ (le_trans hratio ?_)
  · rw [htd]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hp0 (sq_nonneg d),mul_le_mul_of_nonneg_right hp1 (sq_nonneg d)]
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith only [h3])) (sq_nonneg t)
