import Conjectures.Erdos.P114.M0220
import Conjectures.Erdos.P114.M0660
section
noncomputable section
open Polynomial Complex MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace EHP
theorem lintegral_real_curve_interval (f df : ℂ → ℂ) (a b : ℝ)
    (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' (Complex.ofReal '' Icc a b), g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*g (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S<⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real,Real.volume_Icc]
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hne (w : ℂ) (hw : w∈S) : df w≠0 := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hdf t ht
  have he := weighted_hausdorff_image f df S hS hfinite hinj hm hdfc hder hne g hg
  rw [←map_ofReal_restrict (Icc a b)] at he
  have hdfm : AEMeasurable (fun z : ℂ => (‖df z‖₊:ℝ≥0∞)*g (f z))
      (Measure.map Complex.ofReal (volume.restrict (Icc a b))) := by
    rw [map_ofReal_restrict]
    exact hdfc.eNorm.aemeasurable hS.measurableSet |>.mul ((hg.comp hm).aemeasurable)
  rw [lintegral_map' hdfm Complex.continuous_ofReal.measurable.aemeasurable] at he
  simpa only [ENNReal.coe_nnreal_eq,coe_nnNorm] using he
theorem inverse_real_curve_interval_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (a b : ℝ) (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b)) :
    μH[1] (p.eval ⁻¹' (f '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hc : ContinuousOn f S := fun w hw => (hder w hw).hasDerivAt.continuousAt.continuousWithinAt
  have hfin : μH[1] (f '' S)<⊤ := by
    apply hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS
    · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
      simp [hausdorffMeasure_real,Real.volume_Icc]
    · exact fun w hw => ⟨df w,hder w hw⟩
  rw [inverse_length_compact p hn _ (hS.image_of_continuousOn hc) hfin]
  exact lintegral_real_curve_interval f df a b hm hinj hd hdf hdfc
    (inverseSpeed p) (inverseSpeed_measurable p hn)
theorem inverse_real_curve_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (hm : Measurable f)
    (hinj : InjOn f (range Complex.ofReal))
    (hd : ∀ t : ℝ, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t : ℝ, df t≠0)
    (hdfc : ContinuousOn df (range Complex.ofReal)) :
    μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) =
      ∫⁻ t : ℝ, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S : ℕ → Set ℝ := fun k => Icc (-(k:ℝ)) (k:ℝ)
  have hSm : Monotone S := by
    intro j k hjk
    have hh : (j:ℝ)≤k := by exact_mod_cast hjk
    exact Icc_subset_Icc (by linarith) hh
  have hcover : (⋃ k, S k)=univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨k,hk⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨k,abs_le.mp ((le_abs_self t).trans hk |> fun _ => hk)⟩
  let T : ℕ → Set ℂ := fun k => p.eval ⁻¹' (f '' (Complex.ofReal '' S k))
  have hTm : Monotone T := fun j k hjk => preimage_mono (image_mono (image_mono (hSm hjk)))
  have hTcover : (⋃ k,T k)=p.eval ⁻¹' (f '' range Complex.ofReal) := by
    simp only [T,←preimage_iUnion,←image_iUnion,hcover,image_univ]
  have hlim := setLIntegral_iUnion_of_directed (μ:=volume)
    (fun t : ℝ => ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t)) hSm.directed_le
  rw [hcover,Measure.restrict_univ] at hlim
  calc
    _=⨆ k,μH[1] (T k) := by rw [←hTcover]; exact hTm.measure_iUnion
    _=⨆ k,∫⁻ t in S k, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
      apply iSup_congr
      intro k
      have hsub : Complex.ofReal '' S k⊆range Complex.ofReal := image_subset_range _ _
      exact inverse_real_curve_interval_length p hn f df _ _ hm
        (hinj.mono hsub) (fun t _ => hd t) (fun t _ => hdf t) (hdfc.mono hsub)
    _=_ := hlim.symm
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped ENNReal NNReal Topology
namespace EHP
def unitCircleRealParameter (q z : ℂ) : ℂ := (q-z)/(1-q*z)
theorem unitCircleRealParameter_real_no_pole (q : ℂ) (hq : q.im≠0) (t : ℝ) :
    1-q*(t:ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,zero_im] at hi
  have ht : t=0 := (mul_eq_zero.mp (show q.im*t=0 by linarith)).resolve_left hq
  simp [ht] at h
theorem nonreal_sq_ne_one (q : ℂ) (hq : q.im≠0) : q^2≠1 := by
  intro h
  have hh : q^2=(1:ℂ)^2 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h <;> simp [h] at hq
theorem unitCircleRealParameter_inverse (q z : ℂ) (hq : q^2≠1)
    (hz : 1-q*z≠0) :
    unitCircleRealParameter q (unitCircleRealParameter q z)=z := by
  have hnum : 1-q^2≠0 := sub_ne_zero.mpr (Ne.symm hq)
  have hden : 1-q*((q-z)/(1-q*z))=(1-q^2)/(1-q*z) := by field_simp; ring
  unfold unitCircleRealParameter
  rw [hden]
  field_simp
  ring
theorem unitCircleRealParameter_injOn (q : ℂ) (hq : q^2≠1) :
    InjOn (unitCircleRealParameter q) {z : ℂ | 1-q*z≠0} := by
  intro z hz w hw he
  have hh := congrArg (unitCircleRealParameter q) he
  simpa only [unitCircleRealParameter_inverse q z hq hz,
    unitCircleRealParameter_inverse q w hq hw] using hh
theorem unitCircleRealParameter_hasDerivAt (q z : ℂ) (hz : 1-q*z≠0) :
    HasDerivAt (unitCircleRealParameter q)
      ((q^2-1)/(1-q*z)^2) z := by
  have hh := ((hasDerivAt_const z q).sub (hasDerivAt_id z)).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul q)) hz
  simp only [Pi.sub_apply,id_eq,zero_sub,mul_one] at hh
  convert hh using 1 <;> first | rfl | ring
theorem unitCircleRealParameter_norm (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) (t : ℝ) :
    ‖unitCircleRealParameter q t‖=1 := by
  have hq2 := unit_norm_coordinates q hq
  have he : ‖q-(t:ℂ)‖=‖1-q*(t:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,one_re,one_im,mul_zero,sub_zero,zero_add]
    linear_combination (1-t^2)*hq2
  rw [unitCircleRealParameter,norm_div,he]
  exact div_self (norm_ne_zero_iff.mpr (unitCircleRealParameter_real_no_pole q hqi t))
theorem unitCircleRealParameter_real_of_unit (q w : ℂ) (hq : ‖q‖=1) (hw : ‖w‖=1) :
    (unitCircleRealParameter q w).im=0 := by
  have hq2 := unit_norm_coordinates q hq
  have hw2 := unit_norm_coordinates w hw
  unfold unitCircleRealParameter
  rw [div_im,←sub_div]
  apply div_eq_zero_iff.mpr
  left
  simp only [sub_re,sub_im,mul_re,mul_im,one_re,one_im]
  linear_combination -q.im*hw2+w.im*hq2
theorem unitCircleRealParameter_range (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    (unitCircleRealParameter q '' range Complex.ofReal) ∪ {q⁻¹}=sphere (0:ℂ) 1 := by
  have hq0 : q≠0 := norm_pos_iff.mp (by rw [hq]; norm_num)
  ext w
  constructor
  · rintro (⟨z,⟨t,rfl⟩,rfl⟩|hw)
    · simpa only [mem_sphere,dist_zero_right] using unitCircleRealParameter_norm q hq hqi t
    · rw [mem_singleton_iff] at hw
      simp [hw,hq]
  · intro hw
    have hwn : ‖w‖=1 := by simpa only [mem_sphere,dist_zero_right] using hw
    by_cases hend : w=q⁻¹
    · exact Or.inr hend
    have hpole : 1-q*w≠0 := by
      intro he
      apply hend
      apply (mul_left_cancel₀ hq0)
      rw [mul_inv_cancel₀ hq0]
      exact (sub_eq_zero.mp he).symm
    left
    refine ⟨unitCircleRealParameter q w,?_,unitCircleRealParameter_inverse q w
      (nonreal_sq_ne_one q hqi) hpole⟩
    refine ⟨(unitCircleRealParameter q w).re,?_⟩
    apply Complex.ext
    · simp
    · simpa only [ofReal_im] using (unitCircleRealParameter_real_of_unit q w hq hwn).symm
theorem length_eq_real_circle_parameter_integral (p : ℂ[X]) (hn : 0<p.natDegree)
    (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    length p=∫⁻ t : ℝ,
      ENNReal.ofReal (‖q^2-1‖/‖1-q*(t:ℂ)‖^2)*
        inverseSpeed p (unitCircleRealParameter q t) := by
  let f := unitCircleRealParameter q
  let df : ℂ → ℂ := fun z => (q^2-1)/(1-q*z)^2
  have hpole (t : ℝ) := unitCircleRealParameter_real_no_pole q hqi t
  have hdf (t : ℝ) : df t≠0 :=
    div_ne_zero (sub_ne_zero.mpr (nonreal_sq_ne_one q hqi)) (pow_ne_zero 2 (hpole t))
  have hder (t : ℝ) : HasStrictDerivAt f (df t) (t:ℂ) := by
    have hid : AnalyticAt ℂ (fun z : ℂ => z) (t:ℂ) := analyticAt_id
    have hq' : AnalyticAt ℂ (fun _ : ℂ => q) (t:ℂ) := analyticAt_const
    have ho : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) (t:ℂ) := analyticAt_const
    have hd : AnalyticAt ℂ (fun z : ℂ => 1-q*z) (t:ℂ) := ho.sub (hq'.mul hid)
    have ha : AnalyticAt ℂ f (t:ℂ) := (hq'.sub hid).div hd (hpole t)
    convert ha.hasStrictDerivAt using 1
    exact (unitCircleRealParameter_hasDerivAt q t (hpole t)).deriv.symm
  have hi : InjOn f (range Complex.ofReal) :=
    (unitCircleRealParameter_injOn q (nonreal_sq_ne_one q hqi)).mono (by
      rintro z ⟨t,rfl⟩; exact hpole t)
  have hdc : ContinuousOn df (range Complex.ofReal) := by
    apply (continuousOn_const (c := (q^2-1))).div
      (((continuousOn_const (c := (1 : ℂ))).sub ((continuousOn_const (c := q)).mul continuousOn_id)).pow 2)
    rintro z ⟨t,rfl⟩
    exact pow_ne_zero 2 (hpole t)
  have he := inverse_real_curve_length p hn f df
    (by change Measurable (fun z : ℂ => (q-z)/(1-q*z)); fun_prop) hi hder hdf hdc
  have hlen : length p=μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) := by
    let : NullSingletonClass (μH[1] : Measure ℂ) :=
      Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
    have hz : μH[1] (p.eval ⁻¹' {q⁻¹})=0 := (fiber_finite p hn _).measure_zero _
    rw [length,lemniscate_eq_preimage_sphere,←unitCircleRealParameter_range q hq hqi,
      preimage_union]
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hz,add_zero])
    · exact measure_mono subset_union_left
  rw [hlen,he]
  apply lintegral_congr
  intro t
  simp only [df,f,norm_div,norm_pow]
end EHP
end
end
