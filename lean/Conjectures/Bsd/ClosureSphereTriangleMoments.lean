import Mathlib
noncomputable section
open Filter MeasureTheory Topology Set
open scoped ENNReal
/- A one-sided variation of the third vertex of a triangle gives the
distribution of a ratio of two linear observations, weighted by the
positive part of the denominator. These distributions determine a
measure in each affine chart by characteristic functions. Radial
normalization and cancellation of the weight recover the restrictions
to the open hemispheres. In fact the triangle data determine the
original measure without passing through the even moments. -/
namespace DirectionLaw

def slope (a b t : ℝ) := (max a ((1+t)*b) - max a b) / t

lemma near (a b : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), slope a b t = if a ≤ b then b else 0 := by
  by_cases h : a ≤ b
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have h' : a ≤ (1+t)*b := h.trans (by nlinarith)
    rw [slope,max_eq_right h',max_eq_right h,if_pos h,div_eq_iff ht0.ne']
    ring
  · have hc : Continuous (fun t : ℝ => (1+t)*b) := by fun_prop
    have e : ∀ᶠ t in 𝓝[>] (0:ℝ), (1+t)*b < a :=
      (hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).eventually
        (gt_mem_nhds (by simpa using lt_of_not_ge h : (1+(0:ℝ))*b < a))
    filter_upwards [e] with t ht
    rw [slope,max_eq_left ht.le,max_eq_left (lt_of_not_ge h).le,if_neg h,sub_self,zero_div]

lemma bounded {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ‖slope a b t‖ ≤ ‖b‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs,slope,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  rcases le_total b 0 with hn|hn
  · rw [max_eq_left (show (1+t)*b ≤ a by nlinarith), max_eq_left (hn.trans ha), sub_self,abs_zero]
    positivity
  · rw [abs_of_nonneg hn,abs_le]
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (show a ≤ (1+t)*b by nlinarith)]
      constructor <;> nlinarith
    · rw [max_eq_left h]
      rcases le_total a ((1+t)*b) with k|k
      · rw [max_eq_right k]
        constructor <;> nlinarith
      · rw [max_eq_left k]
        constructor <;> nlinarith

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : X → ℝ}

lemma integral_limit (μ : Measure X) [IsFiniteMeasure μ] (ha : Continuous a)
    (hb : Continuous b) (hp : ∀ x, 0 ≤ a x) :
    Tendsto (fun t => ((∫ x, max (a x) ((1+t)*b x) ∂μ) -
      (∫ x, max (a x) (b x) ∂μ)) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, if a x ≤ b x then b x else 0 ∂μ)) := by
  have he (t : ℝ) : ((∫ x, max (a x) ((1+t)*b x) ∂μ) -
      (∫ x, max (a x) (b x) ∂μ)) / t = ∫ x, slope (a x) (b x) t ∂μ := by
    unfold slope
    rw [integral_div,integral_sub]
    all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖b x‖)
  · exact Eventually.of_forall fun t => by unfold slope;fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall fun x => bounded (hp x) ht
  · exact hb.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((near _ (b x) (hp x)).mono fun _ e => e.symm)

end

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : X → ℝ}

def weight (m : Measure X) (u : X → ℝ) := m.withDensity (fun x => ENNReal.ofReal (u x))

lemma finite (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous b) :
    IsFiniteMeasure (weight μ b) := by
  apply isFiniteMeasure_withDensity
  exact (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := μ)).lintegral_lt_top.ne

lemma density (μ : Measure X) [IsFiniteMeasure μ] (ha : Continuous a)
    (hb : Continuous b) (hp : ∀ x, 0 ≤ a x) {S : Set X} (hS : MeasurableSet S)
    (hiff : ∀ x, 0 < b x → (x ∈ S ↔ a x ≤ b x)) :
    weight μ b S = ENNReal.ofReal (∫ x, if a x ≤ b x then b x else 0 ∂μ) := by
  have hi : Integrable (fun x => if a x ≤ b x then b x else 0) μ :=
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (measurableSet_le ha.measurable hb.measurable)
  have hh : (0 : X → ℝ) ≤ᵐ[μ] fun x => if a x ≤ b x then b x else 0 :=
    Eventually.of_forall fun x => by dsimp;split <;> linarith [hp x]
  rw [weight,withDensity_apply _ hS,← lintegral_indicator hS,ofReal_integral_eq_lintegral_ofReal hi hh]
  apply lintegral_congr
  intro x
  by_cases hx : 0 < b x
  · by_cases he : a x ≤ b x <;> simp [indicator,hiff x hx,he]
  · have he := ENNReal.ofReal_of_nonpos (not_lt.mp hx)
    simp only [indicator,apply_ite,he,ENNReal.ofReal_zero,ite_self]

end

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : X → ℝ}

lemma retrieve (m : Measure X) (hb : Continuous b) :
    (weight m b).withDensity (fun x => (ENNReal.ofReal (b x))⁻¹) =
      m.restrict {x | 0 < b x} := by
  let u x := ENNReal.ofReal (b x)
  have hu : Measurable u := hb.measurable.ennreal_ofReal
  have he : u * (fun x => (u x)⁻¹) = {x | 0 < b x}.indicator (1 : X → ℝ≥0∞) := by
    ext x
    by_cases hx : 0 < b x
    · exact (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top).trans
        (indicator_of_mem (show x ∈ {x | 0 < b x} from hx) (1 : X → ℝ≥0∞)).symm
    · simp [u,hx,ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
  change (m.withDensity u).withDensity (fun x => (u x)⁻¹) = _
  rw [← withDensity_mul m hu (by fun_prop), he, withDensity_indicator
    (measurableSet_lt measurable_const hb.measurable),withDensity_one]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] 
variable {μ ν : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def agree (μ ν : Measure (Metric.sphere (0 : E) 1)) :=
  ∀ v w : E, (∫ x, max (max 0 (inner ℝ (x:E) v)) (inner ℝ (x:E) w) ∂μ) =
    ∫ x, max (max 0 (inner ℝ (x:E) v)) (inner ℝ (x:E) w) ∂ν

def dot (u : E) (x : (Metric.sphere (0 : E) 1)) := inner ℝ (x:E) u
def chart (u : E) (x : (Metric.sphere (0 : E) 1)) : E := (dot u x)⁻¹ • (x:E)

lemma dot_cont (u : E) : Continuous (dot u) := by unfold dot; fun_prop
lemma chart_meas (u : E) : Measurable (chart u) := by unfold chart dot; fun_prop

lemma projected (hh : agree μ ν) (u z : E) :
    (weight (X := (Metric.sphere (0 : E) 1)) μ (dot u)).map (fun x => inner ℝ (chart u x) z) =
    (weight (X := (Metric.sphere (0 : E) 1)) ν (dot u)).map (fun x => inner ℝ (chart u x) z) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI := finite μ (dot_cont u)
  let g x := inner ℝ (chart u x) z
  have hg : Measurable g := by
    have hc := chart_meas u
    unfold g
    fun_prop
  apply Measure.ext_of_Iic
  intro r
  let v := (1-r) • u + z
  let a (x : (Metric.sphere (0 : E) 1)) := max 0 (dot v x)
  have ha : Continuous a := continuous_const.max (dot_cont _)
  have hp (x) : 0 ≤ a x := le_max_left _ _
  have eq (x : (Metric.sphere (0 : E) 1)) (hx : 0 < dot u x) :
      x ∈ g ⁻¹' Iic r ↔ a x ≤ dot u x := by
    change inner ℝ ((dot u x)⁻¹ • (x:E)) z ≤ r ↔ max 0 (inner ℝ (x:E) ((1-r) • u + z)) ≤ _
    rw [real_inner_smul_left, inv_mul_le_iff₀ hx, max_le_iff, inner_add_right,
      real_inner_smul_right, and_iff_right hx.le]
    unfold dot
    constructor <;> intro h <;> linarith
  rw [Measure.map_apply hg measurableSet_Iic,Measure.map_apply hg measurableSet_Iic,
    density μ ha (dot_cont u) hp (hg measurableSet_Iic) eq,
    density ν ha (dot_cont u) hp (hg measurableSet_Iic) eq]
  have h (m : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure m] := integral_limit m ha (dot_cont u) hp
  congr 1
  refine tendsto_nhds_unique (h μ) ((h ν).congr ?_)
  intro t
  have ht := hh v ((1+t) • u)
  simp only [real_inner_smul_right] at ht
  unfold a dot
  rw [ht, hh v u]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] 
variable {μ ν : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def normed (x : E) := ‖x‖⁻¹ • x
lemma pull (m : Measure (Metric.sphere (0 : E) 1)) (u : E) :
    ((weight m (dot u)).map (chart u)).map normed =
      (weight m (dot u)).map (fun x : Metric.sphere (0 : E) 1 => (x:E)) := by
  rw [Measure.map_map (by unfold normed; fun_prop) (chart_meas u)]
  apply Measure.map_congr
  rw [EventuallyEq,weight,ae_withDensity_iff (dot_cont u).measurable.ennreal_ofReal]
  refine Eventually.of_forall fun x hx => ?_
  have h := ENNReal.ofReal_ne_zero_iff.mp hx
  have hx' : ‖(x:E)‖ = 1 := by simpa [Metric.mem_sphere] using x.property
  change ‖(dot u x)⁻¹ • (x:E)‖⁻¹ • ((dot u x)⁻¹ • (x:E)) = _
  rw [norm_smul, hx',mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),inv_inv,
    smul_inv_smul₀ h.ne']

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] 
variable {μ ν : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma unique (hh : agree μ ν) : μ = ν := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let D (u : E) := {x : Metric.sphere (0 : E) 1 | 0 < dot u x}
  have hcover : univ ⊆ ⋃ u, D u := by
    intro x _
    have nx : ‖(x:E)‖ = 1 := by simpa [Metric.mem_sphere] using x.property
    apply mem_iUnion.mpr
    refine ⟨(x:E),?_⟩
    change 0 < inner ℝ (x:E) (x:E)
    rw [real_inner_self_eq_norm_sq,nx]
    norm_num
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover D
    (fun u => isOpen_lt continuous_const (dot_cont u)) hcover
  suffices he : μ.restrict (⋃ u ∈ t, D u) = ν.restrict (⋃ u ∈ t, D u) by
    simpa [eq_univ_of_univ_subset ht] using he
  apply Measure.restrict_biUnion_finset_congr.mpr
  intro u _
  haveI := finite μ (dot_cont u)
  haveI := finite ν (dot_cont u)
  have hc : (weight μ (dot u)).map (chart u) = (weight ν (dot u)).map (chart u) := by
    apply Measure.ext_of_charFun
    funext z
    rw [charFun_map_eq_charFun_map_inner_one (chart_meas u).aemeasurable,
      charFun_map_eq_charFun_map_inner_one (chart_meas u).aemeasurable,
      projected hh u z]
  have hw : weight μ (dot u) = weight ν (dot u) := by
    apply (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).map_injective
    rw [← pull μ,← pull ν,hc]
  unfold D
  rw [← retrieve μ (dot_cont u),← retrieve ν (dot_cont u),hw]

end

end DirectionLaw
end

theorem Conjectures.Bsd.ClosureSphereTriangleMoments : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ ν : MeasureTheory.Measure (Metric.sphere (0 : E) 1)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν], (∀ v w : E, (∫ x, max (max 0 (inner ℝ (x : E) v)) (inner ℝ (x : E) w) ∂μ) = ∫ x, max (max 0 (inner ℝ (x : E) v)) (inner ℝ (x : E) w) ∂ν) → ∀ (z v : E) (j : ℕ), (∫ x, inner ℝ (x : E) z ^ (2 * j) ∂(μ.restrict {x : Metric.sphere (0 : E) 1 | inner ℝ (x : E) v ≤ 0})) = ∫ x, inner ℝ (x : E) z ^ (2 * j) ∂(ν.restrict {x : Metric.sphere (0 : E) 1 | inner ℝ (x : E) v ≤ 0})) := by
  intro E _ _ _ _ _ μ ν _ _ h z v j
  have he : μ = ν := DirectionLaw.unique h
  rw [he]
