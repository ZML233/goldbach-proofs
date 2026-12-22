import Mathlib

/- The chart recovery part adapts our proof of
L-bsd-closure-sphere-triangle-moments. Only its measure uniqueness
lemma is needed here, so we include that argument directly. -/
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
namespace TriangleDualChart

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

end TriangleDualChart
end

noncomputable section
open MeasureTheory
/- Extend a functional on pairs (h, -h) by the sum of two upper
gauges. Both components of this extension are positive. The Riesz
representation theorem turns them into finite measures, and the
one-sided variation argument above shows
that the measures agree. The dual of the quotient then detects density. -/
namespace DenseTriangles
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def up (f : C(X, ℝ)) := ‖f ⊔ 0‖

lemma major (f : C(X, ℝ)) (x : X) : f x ≤ up f :=
  (le_sup_left : f ≤ f ⊔ 0) x |>.trans ((f ⊔ 0).apply_le_norm x)

lemma least (f : C(X, ℝ)) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x, f x ≤ a) : up f ≤ a := by
  apply (ContinuousMap.norm_le _ ha).mpr
  intro x
  change ‖max (f x) 0‖ ≤ a
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (h x) ha

lemma scale (t : ℝ) (ht : 0 < t) (f : C(X, ℝ)) : up (t • f) = t * up f := by
  have eq : t • f ⊔ (0 : C(X, ℝ)) = t • (f ⊔ 0) := by
    ext x
    change max (t * f x) 0 = t * max (f x) 0
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
  unfold up
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos ht]

lemma subadd (f g : C(X, ℝ)) : up (f+g) ≤ up f + up g := by
  apply least _ _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  exact add_le_add (major f x) (major g x)

lemma norm_le (f : C(X, ℝ)) : ‖f‖ ≤ up f + up (-f) := by
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  rw [Real.norm_eq_abs,abs_le]
  have u : -f x ≤ up (-f) := major (-f) x
  have a : 0 ≤ up f := norm_nonneg _
  have b : 0 ≤ up (-f) := norm_nonneg _
  change -(up f + up (-f)) ≤ f x ∧ f x ≤ up f + up (-f)
  constructor <;> linarith [major f x]

lemma decompose (l : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ f g : C(X, ℝ) →ₗ[ℝ] ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) ∧
      (∀ x, 0 ≤ x → 0 ≤ g x) ∧ ∀ x, f x - g x = l x := by
  let V := C(X, ℝ)
  let i := LinearMap.fst ℝ V V
  let j := LinearMap.snd ℝ V V
  let M := LinearMap.ker (i+j)
  let p := (l.toLinearMap.comp i).toPMap M
  let N (v : V × V) := ‖l‖ * (up v.1 + up v.2)
  have hs (t : ℝ) (ht : 0 < t) (v : V × V) : N (t • v) = t * N v := by
    change ‖l‖ * (up (t • v.1) + up (t • v.2)) = _
    rw [scale t ht, scale t ht]
    unfold N
    ring
  have ha (v w : V × V) : N (v+w) ≤ N v + N w := by
    rw [show N v + N w = ‖l‖ * (up v.1 + up v.2 + (up w.1 + up w.2)) by unfold N;ring]
    unfold N
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg l)
    rw [add_add_add_comm]
    exact add_le_add (subadd ..) (subadd ..)
  have hp (x : p.domain) : p x ≤ N x.val := by
    have hx : x.val.1 + x.val.2 = 0 := x.property
    have eq : x.val.2 = -x.val.1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hx)
    change l x.val.1 ≤ ‖l‖ * (up x.val.1 + up x.val.2)
    rw [eq]
    exact (le_abs_self _).trans ((l.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le _) (norm_nonneg _)))
  obtain ⟨L,hL,hle⟩ := exists_extension_of_le_sublinear p N hs ha hp
  have pos (x : V × V) (hx : 0 ≤ x) : 0 ≤ L x := by
    have he := hle (-x)
    have hn : N (-x) = 0 := by
      change ‖l‖ * (‖-x.1 ⊔ 0‖ + ‖-x.2 ⊔ 0‖) = 0
      rw [sup_eq_right.mpr (neg_nonpos.mpr hx.1),sup_eq_right.mpr (neg_nonpos.mpr hx.2)]
      simp
    rwa [map_neg,hn,neg_nonpos] at he
  refine ⟨L.comp (LinearMap.inl ℝ V V), L.comp (LinearMap.inr ℝ V V),
    fun x hx => pos (x,0) ⟨hx,le_rfl⟩,fun x hx => pos (0,x) ⟨le_rfl,hx⟩,fun x => ?_⟩
  change L (x,0) - L (0,x) = l x
  rw [← map_sub,show ((x,0) : V × V) - (0,x) = (x,-x) by simp]
  exact hL ⟨(x,-x),show x + -x = 0 from add_neg_cancel x⟩

lemma represent [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (f : C(X, ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ g : C(X, ℝ), (∫ x, g x ∂μ) = f g := by
  let L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun g => g.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ := PositiveLinearMap.mk₀ (f.comp L) (fun g hg => hf (L g) hg)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun g => ?_⟩
  exact RealRMK.integral_rieszMeasure Λ ⟨g,HasCompactSupport.of_compactSpace _⟩

lemma dense_of_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : Submodule ℝ V)
    (h : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ M, l v = 0) → ∀ v, l v = 0) :
    Dense (M : Set V) := by
  let W := M.topologicalClosure
  haveI : IsClosed (W : Set V) := M.isClosed_topologicalClosure
  intro x
  by_contra hx
  have hne : W.mkQL x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero W).mp hx
  obtain ⟨l,_,he⟩ := exists_dual_vector ℝ (W.mkQL x) (norm_ne_zero_iff.mpr hne)
  have h0 : ∀ v ∈ M, (l.comp W.mkQL) v = 0 := by
    intro v hv
    have hh : W.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (M.le_topologicalClosure hv)
    rw [ContinuousLinearMap.comp_apply,hh,map_zero]
  have hg := h _ h0 x
  rw [ContinuousLinearMap.comp_apply,he,RCLike.ofReal_real_eq_id] at hg
  exact hne (norm_eq_zero.mp hg)

end DenseTriangles
end

open DenseTriangles MeasureTheory
theorem Conjectures.Bsd.ClosureSphereDenseTriangles : (by classical exact ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], Dense {x : C(Metric.sphere (0 : E) 1, ℝ) | x ∈ Submodule.span ℝ ({f : C(Metric.sphere (0 : E) 1, ℝ) | ∃ v w : E, ∀ y : Metric.sphere (0 : E) 1, f y = max (max 0 (inner ℝ (y : E) v)) (inner ℝ (y : E) w)} : Set C(Metric.sphere (0 : E) 1, ℝ))}) := by
  intro E _ _ _
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let K := Metric.sphere (0 : E) 1
  let F : Set C(K, ℝ) := {f | ∃ v w : E, ∀ x : K,
    f x = max (max 0 (inner ℝ (x:E) v)) (inner ℝ (x:E) w)}
  apply dense_of_dual (Submodule.span ℝ F)
  intro l hl
  obtain ⟨f,g,hf,hg,hde⟩ := decompose l
  obtain ⟨μ,hμ,hf'⟩ := represent f hf
  obtain ⟨ν,hν,hg'⟩ := represent g hg
  have hm : μ = ν := by
    apply TriangleDualChart.unique
    intro v w
    let q : C(K, ℝ) := ⟨fun x => max (max 0 (inner ℝ (x:E) v)) (inner ℝ (x:E) w), by fun_prop⟩
    have hq : q ∈ F := ⟨v,w,fun _ => rfl⟩
    change (∫ x, q x ∂μ) = ∫ x, q x ∂ν
    rw [hf',hg',←sub_eq_zero,hde,hl q (Submodule.subset_span hq)]
  intro v
  rw [← hde,← hf',← hg',hm,sub_self]
