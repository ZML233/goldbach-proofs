import Mathlib
open MeasureTheory Filter Set CompactlySupportedContinuousMap
open scoped CompactlySupported Topology

theorem Conjectures.Bsd.ClosureSup2RcMixture : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {I : Type*} (M : (I → ℝ) →ₗ[ℝ] ℝ) (Mpos : ∀ (f : I → ℝ) (C : ℝ), (∀ i, 0 ≤ f i ∧ f i ≤ C) → 0 ≤ M f) (μ : I → MeasureTheory.Measure E) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)] {K : ℝ} (hi : ∀ i, MeasureTheory.Integrable (fun z => ‖z‖) (μ i)) (hk : ∀ i, ∫ z, ‖z‖ ∂μ i ≤ K), ∃ ν : MeasureTheory.Measure E, MeasureTheory.IsFiniteMeasure ν ∧ ∀ (f : E → ℝ), Continuous f → ∀ {C : ℝ}, (∀ z, |f z| ≤ C) → ∫ z, f z ∂ν = M (fun i => ∫ z, f z ∂μ i)) := by
  classical
  intro E _ _ _ _ I M Mpos μ _ K hi hk
  have bnd (g : I → ℝ) (c : ℝ) (h : ∀ i, |g i| ≤ c) : |M g| ≤ c * M 1 := by
    have h₁ := Mpos (c • (1 : I → ℝ) - g) (2*c) (by
      intro i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2])
    have h₂ := Mpos (c • (1 : I → ℝ) + g) (2*c) (by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2])
    rw [map_sub,map_smul,smul_eq_mul] at h₁
    rw [map_add,map_smul,smul_eq_mul] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let T : C_c(E, ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i =>
    (integralPositiveLinearMap (μ i)).toLinearMap
  have hb (u : C_c(E,ℝ)) (c : ℝ) (h : ∀ z, |u z| ≤ c) (i : I) : |T u i| ≤ c := by
    change |∫ x, u x ∂μ i| ≤ c
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ i)
      (f := fun x => u x) (C := c) (ae_of_all _ fun x => by simpa using h x)
  let Λ : C_c(E,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (M.comp T) (by
    intro u hu
    refine Mpos (T u) ‖u.toBoundedContinuousFunction‖ (fun i => ⟨?_,?_⟩)
    · exact integral_nonneg (μ := μ i) (f := fun x => u x) (fun x => hu x)
    · exact le_trans (le_abs_self _) (hb u _ (fun x => by
        rw [← Real.norm_eq_abs]
        exact u.toBoundedContinuousFunction.norm_coe_le_norm x) i))
  let ν := RealRMK.rieszMeasure Λ
  choose w hw _ hcomp hw01 using fun n : ℕ =>
    exists_continuous_one_zero_of_isCompact (isCompact_closedBall (0:E) n) isClosed_empty (disjoint_empty _)
  have hfin : IsFiniteMeasure ν := by
    constructor
    have hmono : Monotone (fun n : ℕ => Metric.closedBall (0:E) (n:ℝ)) :=
      fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
    rw [← Metric.iUnion_closedBall_nat (0:E), hmono.measure_iUnion]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (show ENNReal.ofReal (M 1) < ⊤ from ENNReal.ofReal_lt_top)
    let u : C_c(E,ℝ) := ⟨w n,hcomp n⟩
    refine le_trans (RealRMK.rieszMeasure_le_of_eq_one Λ (f := u) (fun x => (hw01 n x).1)
      (isCompact_closedBall (0:E) n) (hw n)) (ENNReal.ofReal_le_ofReal ?_)
    change M (T u) ≤ M 1
    have h := bnd (T u) 1 (hb u 1 (fun z => by
      change |w n z| ≤ 1
      rw [abs_of_nonneg (hw01 n z).1]
      exact (hw01 n z).2))
    simpa using (le_abs_self _).trans h
  refine ⟨ν,hfin,?_⟩
  intro f hf C hc
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  let g : ℕ → C_c(E,ℝ) := fun n =>
    ⟨⟨fun x => w (n+1) x * f x, (w (n+1)).continuous.mul hf⟩,(hcomp (n+1)).mul_right (f' := f)⟩
  have hn (n : ℕ) (x : E) : ‖g n x‖ ≤ C := by
    change ‖w (n+1) x * f x‖ ≤ C
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hw01 _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 _ _).2).trans (hc x)
  have hlim : Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const C) (fun n => ae_of_all _ (hn n))
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
    have he : w (n+1) x = 1 := hw (n+1) (by simp only [Metric.mem_closedBall,dist_zero_right];push_cast;linarith)
    change f x = w (n+1) x * f x
    rw [he,one_mul]
  refine tendsto_nhds_unique hlim ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => (C / ((n:ℝ)+1)) * K * M 1) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n => by linarith : (fun n : ℕ => (n:ℝ)) ≤ (fun n : ℕ => (n:ℝ)+1)) tendsto_natCast_atTop_atTop
    simpa using (((tendsto_const_nhds (x := C)).div_atTop ht).mul_const K).mul_const (M 1)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  change ‖(∫ x, g n x ∂RealRMK.rieszMeasure Λ) - M _‖ ≤ _
  rw [RealRMK.integral_rieszMeasure]
  change ‖M (T (g n)) - M _‖ ≤ _
  rw [← map_sub,Real.norm_eq_abs]
  apply bnd
  intro i
  have hfi : Integrable f (μ i) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hc x)
  change |(∫ x, g n x ∂μ i) - ∫ x, f x ∂μ i| ≤ _
  rw [← integral_sub (g n).integrable hfi,← Real.norm_eq_abs]
  have hpos : 0 < (n:ℝ)+1 := by positivity
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono ((g n).integrable.sub hfi).norm ((hi i).const_mul (C/((n:ℝ)+1))) ?_).trans ?_
  · intro x
    change ‖w (n+1) x * f x - f x‖ ≤ C/((n:ℝ)+1)*‖x‖
    by_cases hx : ‖x‖ ≤ (n:ℝ)+1
    · have he : w (n+1) x = 1 := hw (n+1) (by simpa using hx)
      rw [he,one_mul,sub_self,norm_zero]
      positivity
    rw [← sub_one_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hw01 _ _).2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hw01 (n+1) x).1])).trans ((hc x).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) hc0
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hk i) (by positivity)
